#!/usr/bin/env python3
"""Run the local exact, adversarial and cross-implementation checks.
The full profile includes independent validations and legacy space counters.
All numerical correctness tests keep assertions enabled.
"""
import argparse
from hashlib import sha256
import json
import os
from pathlib import Path
import platform
import resource
import subprocess
import sys
import time
from tempfile import TemporaryDirectory

ROOT=Path(__file__).resolve().parents[1]
CXX=os.environ.get('CXX','c++')
PY=[sys.executable,'-B']
FLAGS=['-std=c++20','-Wall','-Wextra','-Werror']
SOURCES={'frontier':'main','short':'short','ww':'ww','check':'check',
         'checkshort':'checkshort','checkww':'checkww','checkprices':'checkprices','checkbounds':'checkbounds'}

def main():
    if not __debug__: sys.exit('Keep assertions enabled')
    ap=argparse.ArgumentParser()
    ap.add_argument('output',type=Path)
    ap.add_argument('--full',action='store_true')
    ap.add_argument('--sanitize',action='store_true',help='ASan+UBSan on reduced drivers and review probes')
    ap.add_argument('--independent-only',action='store_true',help='only run the full independent tests')
    opts=ap.parse_args()
    out=opts.output.resolve()
    out.mkdir(parents=True,exist_ok=True)
    if (out/'checks.json').exists(): ap.error('choose a fresh destination')
    env=os.environ.copy()
    env['PYTHONDONTWRITEBYTECODE']='1'
    env['PYTHONHASHSEED']='0'
    env['CXX']=CXX
    start=time.monotonic()
    flags=FLAGS+['-O3']
    san=FLAGS+['-O1','-g','-fsanitize=address,undefined','-fno-omit-frame-pointer','-fno-sanitize-recover=all']
    log=[]
    def job(label,cmd,cwd=ROOT,expected=None,sink=None):
        print(label,end=' ',flush=True)
        prior=resource.getrusage(resource.RUSAGE_CHILDREN)
        tick=time.monotonic()
        with (sink or out/(label+'.log')).open('w') as f:
            proc=subprocess.run(cmd,cwd=cwd,env=env,stdout=f,stderr=subprocess.STDOUT)
        t=time.monotonic()-tick
        use=resource.getrusage(resource.RUSAGE_CHILDREN)
        if proc.returncode:
            print((sink or out/(label+'.log')).read_text()[-3500:],file=sys.stderr)
            proc.check_returncode()
        record=dict(step=label,seconds=round(t,5),
                    user_s=round(use.ru_utime-prior.ru_utime,5),
                    system_s=round(use.ru_stime-prior.ru_stime,5))
        if expected:
            actual=json.loads((out/(label+'.log')).read_text())
            ref=json.loads((cwd/expected).read_text())
            if actual!=ref:
                raise ValueError(f'counters differ for {label} from {expected}')
            record['matched']=str(expected)
        log.append(record)
        print(f'PASS {t:.3f}s',flush=True)
    with TemporaryDirectory(prefix='r15-local-') as work:
        work=Path(work)
        more=['--full'] if opts.full else []
        for name,base in SOURCES.items():
            if opts.independent_only and name!='ww': continue
            job('compile-'+name,[CXX,*flags,ROOT/'code'/(base+'.cpp'),'-o',work/name])
        if not opts.independent_only:
            for k in ['check','checkshort','checkww','checkprices','checkbounds']:
                job(k,[work/k,*more])
            for name,cmd in [
                ('io',['test_io.py',work/'frontier',work/'short']),
                ('lots',['test_lots.py',work/'short']),
                ('batch',['test_ww.py',work/'ww']),
                ('intervals',['test_intervals.py',work/'ww']),
                ('scale',['test_scale.py',work/'ww']),
                ('transforms',['test_transforms.py']),
                ('contracts',['test_contract.py',work/'frontier',work/'short',work/'ww']),
                ('boundaries',['test_boundaries.py',work/'frontier']),
                ('hardness',['hardness.py'])]:
                job(name,[*PY,*cmd,*more],ROOT/'code')
            for name in ['bench','wwbench']:
                job('compile-'+name,[CXX,*flags,'-DNDEBUG',ROOT/'experiments'/(name+'.cpp'),'-o',work/name])
                job(name,[work/name,'--check'])
            if opts.full:
                job('space',[*PY,'experiments/space.py'],sink=out/'space.csv')
            if opts.sanitize:
                for k in ['check','checkshort','checkww','checkprices','checkbounds']:
                    job('build-sanitized-'+k,[CXX,*san,ROOT/'code'/(k+'.cpp'),'-o',work/('san-'+k)])
                    job('sanitized-'+k,[work/('san-'+k)])
                job('build-sanitized-ww',[CXX,*san,ROOT/'code/ww.cpp','-o',work/'san-ww'])
                job('sanitized-scale',[*PY,'test_scale.py',work/'san-ww',*more],ROOT/'code')
        if opts.full or opts.independent_only:
            def audit(folder,script,*args,logname=None,ref=None):
                job(logname or folder,[*PY,script,*args],ROOT/'independent'/folder,ref)
            job('matching',[*PY,'review/check_matching.py'])
            if sha256((out/'matching.log').read_bytes()).hexdigest()!=json.loads((ROOT/'evidence/checks/counters.json').read_text())['sha256']['matching']:
                raise ValueError('sparse preference audit mismatch')
            audit('paired','paired.py',ref='checks.json')
            job('whole-frame',[*PY,'reproduce/boxes.py',work/'ww'])
            audit('structure','verify.py')
            audit('short-review','bridge.py',logname='boxes',ref='bridge.json')
            audit('short-review','audit.py',ref='audit.json')
            audit('mixed','replay.py')
            audit('unbounded','check.py','--ww',work/'ww',ref='evidence.json')
            audit('unbounded-review','check.py',ref='check.json')
            audit('margins','run.py','--peer-source',ROOT/'code/ww.cpp')
            audit('narrow-review','audit.py')
            audit('machines','run_checks.py')
            if opts.sanitize:
                audit('short-review','audit.py','--san',logname='sanitized-block',ref='audit-san.json')
                audit('margins','run.py','--peer-source',ROOT/'code/ww.cpp','--sanitize',logname='sanitized-margin')
                audit('narrow-review','audit.py','--sanitize',logname='sanitized-narrow')
    summary=dict(platform=platform.platform(),python=platform.python_version(),full=opts.full,
                 compiler=subprocess.check_output([CXX,'--version'],text=True).splitlines()[0],
                 flags=flags,sanitized_flags=san if opts.sanitize else [],
                 wall_seconds=round(time.monotonic()-start,4),
                 user_seconds=round(sum(r['user_s'] for r in log),4),
                 system_seconds=round(sum(r['system_s'] for r in log),4),
                 child_maxrss_bytes=resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss*
                    (1 if sys.platform=='darwin' else 1024),steps=log)
    (out/'checks.json').write_text(json.dumps(summary,indent=2)+'\n')
    print('PASS',len(log),'stages',summary['wall_seconds'],'s')
if __name__=='__main__':
    main()
