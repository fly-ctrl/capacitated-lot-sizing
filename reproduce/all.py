#!/usr/bin/env python3
"""Run the unpacked artifact. All generated output goes to the requested fresh directory."""
from datetime import datetime, timezone
from hashlib import sha256
from pathlib import Path
import argparse
import json
import os
import resource
import subprocess
import sys
import time

from verify import ROOT, verify_index, correctness, evidence, local_links, speed, formal, check, paired

def main():
    if not __debug__: raise SystemExit('keep assertions enabled')
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('destination',type=Path)
    p.add_argument('--full',action='store_true',help='extend numerical correctness tests and run independent programs')
    p.add_argument('--sanitize',action='store_true',help='also build sanitizer probes')
    p.add_argument('--performance',action='store_true',help='repeat both five-trial studies and the multi-seed measurements and check all deterministic columns')
    p.add_argument('--lean',action='store_true',help='compile and replay all Lean sources with the prepared environment')
    p.add_argument('--paper',action='store_true',help='rebuild the paper with pdflatex')
    p.add_argument('--identical-pdf',action='store_true',help='like --paper but require the same PDF bytes')
    opts=p.parse_args()
    dest=opts.destination.resolve()
    dest.mkdir(parents=True,exist_ok=True)
    if any(dest.iterdir()): p.error('choose a fresh destination')
    tick=time.monotonic()
    start=datetime.now(timezone.utc)
    env=dict(os.environ,PYTHONDONTWRITEBYTECODE='1',PYTHONHASHSEED='0')
    data={'start':start.isoformat(),'entries':verify_index(),'links':local_links(),'archived':evidence()}
    def stage(name,path,*args):
        begin=time.monotonic()
        print('run',name,flush=True)
        file=dest/(name+'.log')
        with file.open('w') as out:
            s=subprocess.run([sys.executable,'-B',path,*args],env=env,cwd=ROOT,stdout=out,stderr=subprocess.STDOUT)
        if s.returncode:
            print(file.read_text(errors='replace')[-3500:],file=sys.stderr)
            s.check_returncode()
        elapsed=round(time.monotonic()-begin,3)
        data.setdefault('seconds',{})[name]=elapsed
        print('PASS',name,elapsed,'s',flush=True)
    stage('examples','reproduce/demo.py')
    args=[]
    if opts.full: args.append('--full')
    if opts.sanitize: args.append('--sanitize')
    stage('tests','reproduce/check.py',dest/'checks',*args)
    archived=ROOT/'evidence'
    if opts.full and opts.sanitize:
        data['test_stages']=correctness(dest/'checks')
        check(data['test_stages']==data['archived']['tests'],'test profile')
    if opts.full:
        exact=['space.csv','check.log','checkshort.log','checkww.log','checkprices.log','checkbounds.log',
               'bench.log','wwbench.log','matching.log']
        saved=json.loads((archived/'checks/counters.json').read_text())
        for x in exact:
            blob=(dest/'checks'/x).read_bytes()
            if x=='space.csv':
                check((archived/'checks'/x).read_bytes()==blob,x)
            else:
                check(sha256(blob).hexdigest()==saved['sha256'][x[:-4]],x)
        same_json=['io','intervals','scale','transforms','contracts','boundaries','batch','hardness','lots','paired','whole-frame','boxes','unbounded','unbounded-review','short-review']
        for x in same_json:
            def read(path): return json.loads((path/'checks'/(x+'.log')).read_text())
            check(saved[x]==read(dest),x)
        data['counter_files']=len(exact)+len(same_json)
        stage('alternative','review/alternative.py')
        alt=json.loads((dest/'alternative.log').read_text())
        check(alt==json.loads((archived/'alternative.json').read_text()),'alternative source model checks')
        data['alternative_inputs']=alt['counts']['inputs']
    if opts.performance:
        for key,program in [('ww','wwrun.py'),('performance','run.py')]:
            stage(key,'experiments/'+program,dest/key,'--full')
            results=speed(dest/key,key=='ww')
            check(results==speed(archived/key,key=='ww'),('deterministic benchmark data',key))
            data[key+'_method_cases']=len(results)
        stage('paired','experiments/paired.py',dest/'paired')
        multi=paired.summary(dest/'paired')
        check(multi==paired.summary(archived/'paired'),'paired identities')
        data['paired_method_cases']=len(multi)
    if opts.lean:
        stage('lean','reproduce/lean.py',dest/'formal')
        data['lean']=formal(dest/'formal')
        check(data['lean']==data['archived']['lean'],'proof counts')
        for x in ['axioms.tsv','modules.tsv','signatures.tsv']:
            def lines(path): return sorted((path/'formal'/x).read_text().splitlines())
            check(lines(dest)==lines(archived),x)
        data['same_declarations']=True
    if opts.paper or opts.identical_pdf:
        stage('article','reproduce/paper.py',dest/'pdf')
        name='pdf/lot-sizing.pdf'
        contents=(dest/name).read_bytes()
        data['article_sha256']=sha256(contents).hexdigest()
        data['same_pdf']=contents==(ROOT/'output'/name).read_bytes()
        if opts.identical_pdf: check(data['same_pdf'],'PDF changed')
    check(verify_index()==data['entries'],'changed source files')
    data['end']=datetime.now(timezone.utc).isoformat()
    data['elapsed_seconds']=round(time.monotonic()-tick,3)
    usage=resource.getrusage(resource.RUSAGE_CHILDREN)
    data['max_child_rss_bytes']=usage.ru_maxrss*(1 if sys.platform=='darwin' else 1024)
    data['child_cpu_seconds']=round(usage.ru_utime+usage.ru_stime,3)
    data['status']='pass'
    out=json.dumps(data,indent=2)
    (dest/'result.json').write_text(out+'\n')
    print(out)
if __name__=='__main__': main()
