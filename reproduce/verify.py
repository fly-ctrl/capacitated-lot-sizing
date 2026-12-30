#!/usr/bin/env python3
"""Offline integrity and cross-foot checks. No optional packages and no external lookups."""
from collections import Counter, defaultdict
import claims
import paper as article
from urllib.parse import unquote
from hashlib import sha256
from pathlib import Path
import argparse
import csv
import json
import math
import re
import statistics
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT/'experiments'))
import paired, tables
MANIFEST = 'MANIFEST.sha256'
FOLDERS = 'LICENSES code evidence examples experiments independent lean output paper reproduce review'.split()
DOCS = 'CITATION.bib LICENSE.md README.md README.zh-CN.md REPRODUCING.md NOTICE.md VERSION .gitignore .gitattributes'.split()
IGNORE = {'.DS_Store', '__pycache__', '.lake', '.lean-tmp'}
REPS = 5

def check(ok, cause):
    if not ok:
        raise ValueError(cause)

def logical_files():
    for k in DOCS:
        p=ROOT/k
        check(p.is_file() and not p.is_symlink(),k)
        yield p
    def inside(d):
        for p in sorted(d.iterdir()):
            if p.name in IGNORE:
                continue
            check(not p.is_symlink(),f'symlink: {p}')
            if p.is_dir():
                yield from inside(p)
            else:
                check(p.is_file() and p.suffix not in {'.olean','.ilean','.pyc','.o','.a','.so','.dylib'},
                      f'non-source artifact: {p}')
                yield p
    for k in FOLDERS:
        p=ROOT/k
        check(p.is_dir() and not p.is_symlink(),k)
        yield from inside(p)

def index():
    items = sorted(logical_files())
    return ''.join(f'{sha256(p.read_bytes()).hexdigest()}  {p.relative_to(ROOT).as_posix()}\n' for p in items)

def verify_index():
    check(not (ROOT/MANIFEST).is_symlink(),'unexpected manifest symlink')
    expected = (ROOT / MANIFEST).read_text(encoding='utf8').splitlines()
    actual = index().splitlines()
    if expected != actual:
        raise ValueError(f'manifest mismatch. Examples: {sorted(set(expected)^set(actual))[:6]}')
    return len(actual)

def local_links():
    count, bad = 0, []
    allowed=set(logical_files())|{ROOT/MANIFEST}
    dirs={d for p in allowed for d in p.parents if d.is_relative_to(ROOT)}
    lines={}
    for path in allowed:
        if path.suffix != '.md': continue
        text = path.read_text()
        for label in re.findall(r'\[([^]\n]*)\]\([^) \n]+\)',text):
            check(label.count(chr(96))%2==0,('unbalanced code span in link',path.name,label))
        for dest in re.findall(r'\[[^]\n]*\]\(([^)\n ]+)\)',text):
            if dest.startswith(('https:','http:','mailto:')): continue
            target,_,anchor=dest.partition('#')
            p=(path.parent / unquote(target)).resolve() if target else path
            ok=p in allowed or p in dirs
            if ok and anchor.startswith('L') and p.suffix=='.lean':
                span=re.fullmatch(r'L(\d+)(?:-L(\d+))?',anchor)
                if p not in lines: lines[p]=len(p.read_text().splitlines())
                ok=span is not None and 0<int(span[1])<=int(span[2] or span[1])<=lines[p]
            if not ok: bad.append((str(path.relative_to(ROOT)),dest))
            count += 1
    check(not bad,bad)
    return count

def records(p):
    with p.open(newline='') as fp:
        if p.suffix=='.tsv':
            return list(csv.DictReader(fp,delimiter='\t',quoting=csv.QUOTE_NONE))
        return list(csv.DictReader(fp))

def speed(folder, lot):
    env=json.loads((folder/'environment.json').read_text())
    key=lambda r:(r['family'],int(r['n']),r['method'])
    summary=records(folder/'summary.csv')
    summary_map={key(r):r for r in summary}
    runs=records(folder/'runs.csv')
    families,plans,groups = {},{},defaultdict(list)
    fields='value cells extra visits nonintegral' if lot else 'value terms cells extra switched'
    for r in runs:
        k=key(r)
        groups[k].append(r)
        check(float(r['seconds'])>0 and int(r['peak_bytes'])>=int(r['before_bytes'])>0,k)
        token=(r['seed'],r['q'],r['H'],r['value'],r['digest'])
        check(families.setdefault(k[:2],token)==token,('instance disagreement',k))
        if lot and k[2] in ('narrow','grid','mixed'):
            check(plans.setdefault(k[:2],r['plan'])==r['plan'],('plan disagreement',k))
        if not lot:
            check(0<=int(r['terms'])<=2*k[1],('oversized certificate',k))
    wanted=(60,153,765) if lot else (43,266,1330)
    check((len(families),len(summary),len(runs))==wanted,folder.name)
    check(set(summary_map)==set(groups) and len(summary_map)==len(summary),'summary cases')
    check((env['cases'],env['methods_and_sizes'],env['children'])==wanted,'environment totals')
    check(env['reps']==REPS and env['full'] and env['order_seed']==729013 and env['input_seed']==12289,'protocol')
    check(math.isclose(sum(float(r['seconds']) for r in runs),env['seconds_sum'],abs_tol=1e-7),'sum')
    identity={}
    for k,g in groups.items():
        r=summary_map[k]
        check(sorted(int(x['trial']) for x in g)==list(range(1,REPS+1)),k)
        check(int(r['trials'])==REPS,k)
        times=[float(x['seconds']) for x in g]
        rss=[int(x['peak_bytes'])/2**20 for x in g]
        check(float(r['median_sec'])==statistics.median(times) and float(r['min_sec'])==min(times)
              and float(r['max_sec'])==max(times),('time',k))
        check(r['median_MiB']==f'{statistics.median(rss):.4f}' and r['max_MiB']==f'{max(rss):.4f}',('rss',k))
        check(all(x[c]==r[c] for x in g for c in fields.split()),('counters',k))
        select=('seed q H digest '+fields+(' plan' if lot else ' C')).split()
        ident=tuple(g[0][c] for c in select)
        check(all(tuple(x[c] for c in select)==ident for x in g),('across runs',k))
        check(g[0]['seed']==str(env['input_seed']),k)
        identity[k]=ident
    return identity

def formal(folder):
    info=json.loads((folder/'receipts.json').read_text())
    rows=records(folder/'axioms.tsv')
    mods=records(folder/'modules.tsv')
    names={r['declaration'] for r in rows}
    known={'Classical.choice','propext','Quot.sound'}
    actual={x for r in rows for x in r['axioms'].split(',') if x}
    check(actual==set(info['axioms'])==known,'nonstandard proof dependency')
    by_module=Counter(r['module'] for r in rows)
    thms=Counter(r['module'] for r in rows if r['isTheorem']=='true')
    check(len(rows)==len(names)==info['declarations'] and sum(thms.values())==info['theorems'],'totals')
    check(all(r['isTheorem'] in ('true','false') for r in rows),'theorem flags')
    check({r['module']:int(r['declarations']) for r in mods}==by_module,'declarations')
    check({r['module']:int(r['theorems']) for r in mods}==thms,'proof counts')
    check(len(mods)==info['audited_modules']==len(thms),'proof modules')
    sources={'Charge.'+p.stem for p in (ROOT/'lean/Charge').glob('*.lean')}
    sources|={p.stem for p in (ROOT/'independent').glob('*/*.lean')}
    check(sources==set(thms),'source coverage')
    check(sorted(info['checked_modules'])==sorted(sources|{'Charge'}),'named replays')
    expressions=records(folder/'signatures.tsv')
    seq=lambda records:sorted((r['module'],r['isTheorem'],r['declaration']) for r in records)
    check(seq(rows)==seq(expressions),'actual declaration types')
    check(sum(int(r['start'])>0 for r in expressions)==info['source_ranges'],'source ranges')
    origin={'Charge.'+p.stem:p for p in (ROOT/'lean/Charge').glob('*.lean')}
    origin.update({p.stem:p for p in (ROOT/'independent').glob('*/*.lean')})
    limits={m:len(p.read_text().splitlines()) for m,p in origin.items()}
    for r in expressions:
        check(r['type'].strip() and 0<=int(r['start'])<=int(r['end'])<=limits[r['module']]+1,r['declaration'])
    dep=info['dependencies']
    lock=ROOT/'lean/lake-manifest.json'
    pins={p['name']:p['rev'] for p in json.loads(lock.read_text())['packages']}
    check(dep['manifest_sha256']==sha256(lock.read_bytes()).hexdigest(),'Lean lockfile')
    check(all(pins[k]==v for k,v in dep['git_revisions'].items()),'reported dependency revision')
    check(claims.verify(folder)>0,'reviewed correspondence')
    return len(rows),sum(thms.values()),len(mods)

def correctness(folder):
    c=json.loads((folder/'checks.json').read_text())
    names={x['step'] for x in c['steps']}
    check(len(names)==len(c['steps'])==54 and c['full'] and c['sanitized_flags'],'test stages')
    saved=json.loads((ROOT/'evidence/checks/counters.json').read_text())
    archived=folder.resolve()==(ROOT/'evidence/checks').resolve()
    if not archived:
        for key in names:
            if key!='space': check((folder/(key+'.log')).is_file(),key)
        for k,h in saved['sha256'].items():
            check(sha256((folder/(k+'.log')).read_bytes()).hexdigest()==h,k)
    def result(k):
        return saved[k] if archived else json.loads((folder/(k+'.log')).read_text())
    check(saved['totals']==dict(clock=1799617,ww=1695481,quotes=120000,short=5018502,
          rejections=34,ww_agreements=15668,clock_agreements=55000),'archived counts')
    s=records(folder/'space.csv')
    for r in s:
        n=int(r['n'])
        check(int(r['D_nonzero'])==n*(n+1)//2 and int(r['D_zero_runs'])==n-2,n)
        check(int(r['proof_minimum'])<=int(r['live_D'])<=int(r['live_DG'])<=int(r['peak_DG'])
              <=int(r['allocated_DG']),n)
        check(int(r['new_node_slots'])==int(r['new_row_slots'])==n,n)
    check(len(s)==14 and s[-1]['n']=='65536','space grid')
    for k,need in [('check','cases 1799617'),('checkww','OK WW nInstances 1695481'),
                   ('checkprices','OK priced 120000'),('checkshort','PASS cases=5018502')]:
        check(archived or need in (folder/(k+'.log')).read_text(),k)
    check(archived or 'PASS rejections 34' in (folder/'checkbounds.log').read_text(),'boundary profile')
    for f,k,n in [('transforms','window_instances',4096),('transforms','discount_instances',4096),('boundaries','instances',4228),('intervals','instances',7212),('intervals','cpp_intervals',5901),('lots','independent_prefix_checks',159967),
                  ('io','independent_prefix_checks',6005),('contracts','invalid_certificates_or_prefixes',21)]:
        check(result(f)[k]==n,('counter',f,k))
    scaled=result('scale')
    check(scaled['instances']==scaled['intervals']==scaled['mixed']==8192 and
          scaled['over_int64']==5665 and scaled['prefixes']==88996 and scaled['narrow']==4096
          and scaled==result('sanitized-scale'), 'high range')
    return len(names)

def evidence():
    root=ROOT/'evidence'
    counts={'tests':correctness(root/'checks'),'lean':formal(root/'formal')}
    for key in ['ww','performance']:
        counts[key]=len(speed(root/key,key=='ww'))*REPS
    counts['paired']=len(paired.summary(root/'paired'))*paired.REPS
    check((ROOT/'experiments/RESULTS.md').read_text()==tables.render(),'results tables')
    for q in ['space.csv']:
        check((root/q).read_bytes()==(root/'checks'/q).read_bytes(),q)
    paper=(ROOT/'output/pdf/lot-sizing.pdf').read_bytes()
    layout=json.loads((root/'layout.json').read_text())
    check(layout['bytes']==len(paper) and layout['sha256']==sha256(paper).hexdigest(),'article record')
    check(layout['page_count']==len(layout['pages'])>0,'paper length')
    check([r['page'] for r in layout['pages']]==list(range(1,layout['page_count']+1)),'page order')
    check((ROOT/'paper/measurements.tex').read_text()==article.table(),'TeX results')
    for k in article.FIGS:
        check((ROOT/'paper/assets'/(k+'.pdf')).read_bytes().startswith(b'%PDF-'),'graphic '+k)
    counts['pages']=layout['page_count']
    alt=json.loads((root/'alternative.json').read_text())
    info=alt['counts']
    check(alt['WW_postponement']==[3,4] and alt['uniform_rates']==5,'fee counterexamples')
    check(info['inputs']==6000 and info['feasible_prefixes']==24256,'comparison inputs')
    for mode in ('capped','fixed','unit'):
        check(info[mode+'_prefix_checks']==info['feasible_prefixes'],'comparison prefixes')
        check(info[mode+'_rescues']==info['infeasible_inputs']==727,'feasibility guard')
        check(info[mode+'_alternative_available']==21970,'usable alternatives')
    box=json.loads((root/'checks/counters.json').read_text())['whole-frame']
    check(box['accepted']+box['rejected']==box['instances']==2846 and box['cpp_values']==5692,'off-box counts')
    counts['reviewed_claims']=claims.verify(root/'formal')
    check(counts['reviewed_claims']==102,'reviewed groups')
    check((counts['ww'],counts['performance'],counts['paired'])==(765,1330,1116),'timed runs')
    return counts

if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--evidence-only',action='store_true',help='recalculate the stored summaries without a manifest')
    a=p.parse_args()
    if not a.evidence_only:
        print('verified files',verify_index(),'local links',local_links())
    print('PASS',json.dumps(evidence()))
