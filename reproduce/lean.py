#!/usr/bin/env python3
"""Clean compile, declaration-wide audit and named kernel replays.
Use a prepared Mathlib search path. No implicit package installation.
"""
import argparse
from pathlib import Path
from hashlib import sha256
import os
import re
import resource
import shutil
from subprocess import run, PIPE, STDOUT
import sys
from tempfile import TemporaryDirectory
import time
import json
from collections import Counter

ROOT=Path(__file__).resolve().parents[1]
PROJ=ROOT/'lean'
AUX=ROOT/'independent'
EXTRA=[*sorted((AUX/'structure').glob('*.lean')),
       *sorted((AUX/'machines').glob('*.lean')),*sorted((AUX/'unbounded-review').glob('*.lean')),
       AUX/'pricing'/'Surcharge.lean', AUX/'paired'/'Paired.lean']
ALLOWED={'propext','Classical.choice','Quot.sound'}
FORBID=r'\b(sorry|admit|axiom|unsafe|native_decide|implemented_by|extern|partial_fixpoint)\b'

def check(cmd,tmp,env):
    step=run(cmd,cwd=tmp,env=env,text=True,stdout=PIPE,stderr=STDOUT)
    if step.returncode:
        print(step.stdout, file=sys.stderr)
        step.check_returncode()
    return step.stdout

def environment():
    env=os.environ.copy()
    path=env.get('R15_MATHLIB_PATH') or env.get('LEAN_PATH')
    if not path and (PROJ/'.lake/packages/mathlib').is_dir():
        path=check(['lake','env','printenv','LEAN_PATH'],PROJ,env).strip()
    if not path:
        raise SystemExit('Set R15_MATHLIB_PATH to Mathlib and dependency lib/lean directories, '
                         'or prepare the pinned packages with lake exe cache get in lean/.')
    deps=[]
    for part in path.split(os.pathsep):
        if not part: continue
        p=Path(part).resolve()
        if p.is_dir() and not (p/'Charge').exists() and not (p/'Charge.olean').exists():
            deps.append(str(p))
    if not any((Path(p)/'Mathlib/Data/Real/Basic.olean').is_file() for p in deps):
        raise SystemExit('No compatible compiled Mathlib in search path')
    env['LEAN_PATH']=os.pathsep.join(deps)
    env['LEAN_NUM_THREADS']='2'
    return env

def dependencies(env):
    """Check revisions for discoverable local Git checkouts, without fetching.
    Compiled dependency caches themselves remain a trusted input.
    """
    manifest=PROJ/'lake-manifest.json'
    packages={p['name']:p['rev'] for p in json.loads(manifest.read_text())['packages']}
    found={}
    search=env['LEAN_PATH'].split(os.pathsep)
    for d in search:
        p=Path(d)
        if any((p/(n.replace('.','/')+'.olean')).exists() for n in inputs()):
            raise ValueError('a project module is already present in LEAN_PATH')
        if len(p.parents)<4: continue
        repo=p.parents[3]
        if (repo.name not in packages or not (repo/'.git').exists()
            or not shutil.which('git')): continue
        rev=check(['git','--no-optional-locks','rev-parse','--verify','HEAD'],repo,env).strip()
        if rev!=packages[repo.name]: raise ValueError('dependency revision: '+repo.name)
        found[repo.name]=rev
    return dict(manifest_sha256=sha256(manifest.read_bytes()).hexdigest(),
                git_revisions=found,compiled_paths=len(search))

def inputs():
    paths={'Charge.'+p.stem:p for p in sorted((PROJ/'Charge').glob('*.lean'))}
    paths.update({f.stem:f for f in EXTRA})
    paths['Charge']=PROJ/'Charge.lean'
    return paths

def prepare(tmp,paths):
    graph={}
    for name,p in paths.items():
        s=p.read_text(encoding='utf8')
        if re.search(FORBID,s): raise ValueError(f'unsupported proof feature in {p.name}')
        target=tmp/(name.replace('.','/')+'.lean')
        target.parent.mkdir(parents=True,exist_ok=True)
        target.write_text(s,encoding='utf8')
        graph[name]=set(re.findall(r'^import ([A-Za-z.0-9_]+)',s,re.M)) & set(paths)
    if graph['Charge']!={k for k in paths if k.startswith('Charge.')}:
        raise ValueError('Incomplete umbrella imports')
    order=[]
    while graph:
        ready=sorted(k for k in graph if not graph[k])
        if not ready: raise ValueError('cycle')
        for k in ready:
            graph.pop(k)
            order.append(k)
        for D in graph.values(): D.difference_update(ready)
    extra=[p.stem for p in EXTRA]
    for script in ('Audit','Signatures'):
        source=(PROJ/(script+'.lean')).read_text()
        source=source.replace('import Charge\n','import Charge\n'+
                              ''.join('import '+n+'\n' for n in extra))
        flag='if !('+chr(96)+'Charge).isPrefixOf md then continue'
        assert source.count(flag)==1
        source=source.replace(flag,'unless ['+', '.join(chr(96)+n for n in paths)+'].contains md do continue')
        (tmp/(script+'All.lean')).write_text(source,encoding='utf8')
    return order

def audit(text,out,paths):
    head,*rows=text.splitlines()
    print(head,flush=True)
    keys=set()
    modules=Counter()
    proofs=Counter()
    deps=set()
    for line in rows:
        md,proof,name,axs=line.split('\t')
        assert md in paths and name not in keys and proof in {'true','false'}
        keys.add(name)
        modules[md]+=1
        if proof=='true': proofs[md]+=1
        deps.update(a for a in axs.split(',') if a)
    assert deps<=ALLOWED
    missing=set(paths)-{'Charge'}-set(proofs)
    if missing: raise ValueError('Unaudited modules: '+str(missing))
    assert head==f'checked {len(keys)} declarations including {sum(proofs.values())} theorems'
    assert {'Charge.WW.Series.optimized','Charge.WW.Series.feasible','Charge.WW.price_minimum',
            'Charge.WW.Mark.split_move','Charge.Unbounded.center_cost','Charge.WW.Grid.count',
            'Charge.WW.Mark.cutoff','Charge.WW.Mark.branch','Charge.WW.Mark.mass_rows',
            'Charge.WW.Mark.byKey_spec','Charge.WW.Mark.byMass_spec','Charge.WW.Mark.ValidRow.meld',
            'Charge.WW.Mark.Ledger.wrap_band','Charge.WW.Mark.Ledger.combine',
            'Charge.WW.Mark.Exact.split','Charge.WW.Mark.Denom.code60','Charge.WW.Mark.code_quotient',
            'Charge.WW.Mark.Supports.fee_ok','Charge.WW.Mark.shift_spec','Charge.WW.Mark.rounds_space',
            'Charge.WW.Finite.space','Charge.WW.Finite.simulate','Charge.WW.Finite.stop',
            'Charge.WW.Finite.integer_optimum','Charge.WW.Finite.causal','Charge.WW.Finite.optimal',
            'Charge.WW.Discount.optimum','Charge.WW.Discount.forward_plan','Charge.WW.Discount.reverse_plan',
            'Charge.WW.Window.optimal','Charge.WW.Window.iff_plan','Charge.WW.Illustration.result',
            'Charge.WW.Stream.integer_optimum','Charge.WW.Stream.causal','Charge.WW.Stream.optimal',
            'Charge.WW.Quote.Data.optimized','Charge.WW.Quote.Data.Plan.minimal',
            'Charge.WW.Quote.Data.recover','Charge.WW.Quote.Data.profile_exact',
            'Charge.Plant.idle_sound','Charge.Plant.idle_generated','Charge.Plant.Physical.idle_data',
            'Charge.Signed.optimal','Charge.Signed.generated','Charge.Signed.sound',
            'Charge.Unbounded.Witness.exact_box','Charge.Unbounded.Witness.terminal_separation',
            'Charge.Surcharge.Source.subset_iff','Charge.Surcharge.Feasible.integer_witness',
            'Charge.Surcharge.Source.productionEquiv','Charge.Surcharge.Source.result_iff',
            'Charge.Surcharge.Table.test_iff','Charge.Surcharge.Table.transition_count',
            'Charge.Paired.Data.minimum','Charge.Paired.Data.accepted_iff',
            'Charge.Paired.Data.exact_count','Charge.Paired.chosen_count',
            'Charge.Paired.Data.true_minimum','Charge.Paired.Data.oracle_count',
            'Charge.Paired.Data.serial_equiv','Charge.Paired.count_growth'}<=keys
    (out/'axioms.tsv').write_text('module\tisTheorem\tdeclaration\taxioms\n'+'\n'.join(rows)+'\n')
    (out/'modules.tsv').write_text('module\tdeclarations\ttheorems\n'+
        ''.join(f'{k}\t{modules[k]}\t{proofs[k]}\n' for k in sorted(modules)))
    return dict(declarations=len(keys),theorems=sum(proofs.values()),
                axioms=sorted(deps),audited_modules=len(proofs))

def signatures(text,out,paths):
    head,*rows=text.splitlines()
    if head!='module\tstart\tend\tisTheorem\tdeclaration\ttype': raise ValueError(head)
    ax={(m,flag,n) for m,flag,n,_ in
        (s.split('\t') for s in (out/'axioms.tsv').read_text().splitlines()[1:])}
    limits={m:len(p.read_text().splitlines()) for m,p in paths.items()}
    located=0
    for row in rows:
        m,start,end,flag,name,expr=row.split('\t')
        ax.remove((m,flag,name))
        if not expr.strip() or not (0<=int(start)<=int(end)<=limits[m]+1):
            raise ValueError(row)
        located+=int(start)>0
    if ax or not located: raise ValueError('type/axiom inventory mismatch')
    (out/'signatures.tsv').write_text(text)
    return located

def main():
    if not __debug__: raise RuntimeError("keep Python assertions enabled")
    parser=argparse.ArgumentParser()
    parser.add_argument('output',type=Path)
    out=parser.parse_args().output.resolve()
    out.mkdir(parents=True,exist_ok=True)
    if (out/'receipts.json').exists(): parser.error('choose a fresh output path')
    env=environment()
    trusted=dependencies(env)
    lean=shutil.which(env.get('LEAN','lean'))
    checker=shutil.which(env.get('LEANCHECKER','leanchecker'))
    if not lean or not checker: raise SystemExit('Lean 4.33.1 and leanchecker required')
    start=time.monotonic()
    with TemporaryDirectory(prefix='WW-check-') as td:
        tmp=Path(td)
        shutil.copyfile(PROJ/'lean-toolchain',tmp/'lean-toolchain')
        version=check([lean,'--version'],tmp,env).strip()
        if not re.search(r'\bversion 4\.33\.1\b',version): raise ValueError(version)
        print(version,flush=True)
        env['LEAN_PATH']=os.pathsep.join([td,env['LEAN_PATH']])
        paths=inputs()
        order=prepare(tmp,paths)
        flags=['-j2','-DwarningAsError=true','-DautoImplicit=false']
        log=[]
        for k in order:
            base=k.replace('.','/')
            result=check([lean,*flags,'-o',base+'.olean',base+'.lean'],tmp,env)
            if result.strip():
                for line in result.splitlines():
                    if not ('depends on axioms' in line or 'does not depend on any axioms' in line):
                        raise ValueError(line)
                log.append(result.strip())
            print('compiled',k,flush=True)
        (out/'named.txt').write_text('\n'.join(log)+'\n')
        result=check([lean,*flags,'AuditAll.lean'],tmp,env)
        counts=audit(result,out,paths)
        result=check([lean,*flags,'SignaturesAll.lean'],tmp,env)
        counts['source_ranges']=signatures(result,out,paths)
        counts['dependencies']=trusted
        verified=[]
        # In this Lean release a namespace argument also replays all
        # matching submodules. Require exact coverage, once per module.
        for k in ['Charge', *[p.stem for p in EXTRA]]:
            reply=check([checker,'-v',k],tmp,env)
            wanted=sorted(md for md in order if md==k or md.startswith(k+'.'))
            if sorted(reply.strip().splitlines())!=['replaying '+md for md in wanted]:
                raise ValueError(reply)
            for md in wanted: print('replaying',md,flush=True)
            verified+=wanted
        if sorted(verified)!=sorted(order):
            raise ValueError('replay set mismatch')
        log=dict(counts,lean=version,check_flags=flags,
                 checked_modules=verified,elapsed_seconds=round(time.monotonic()-start,3))
        use=resource.getrusage(resource.RUSAGE_CHILDREN)
        log.update(child_user_seconds=round(use.ru_utime,3),child_system_seconds=round(use.ru_stime,3),
                   max_child_rss_bytes=use.ru_maxrss*(1 if sys.platform=='darwin' else 1024))
        (out/'receipts.json').write_text(json.dumps(log,indent=2)+'\n')
        print('PASS',len(verified),'named kernel replays',flush=True)

if __name__=='__main__':
    main()
