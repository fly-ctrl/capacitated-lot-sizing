#!/usr/bin/env python3
"""Solve all bundled examples, including both integer variants and exact rational checks."""
import json
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

ROOT=Path(__file__).resolve().parents[1]
C=ROOT/'code'
EX=ROOT/'examples'
PY=[sys.executable,'-B']
CXX=os.getenv('CXX','c++')

def solve(cmd,src,dst):
    with src.open('rb') as x,dst.open('wb') as y:
        subprocess.run(cmd,stdin=x,stdout=y,check=True)

def main():
    if not __debug__:
        raise RuntimeError('keep assertions enabled')
    with TemporaryDirectory(prefix='r15-demo-') as work:
        tmp=Path(work)
        for name in ['ww','main']:
            subprocess.run([CXX,'-std=c++20','-O3','-Wall','-Wextra','-Werror',
                            C/(name+'.cpp'),'-o',tmp/name],check=True)
        for name in ['ww','rational','figure']:
            inp=EX/(name+'.in')
            target=EX/(name+'.sol')
            cmds=[[*PY,C/'planww.py']]
            if name=='ww':
                cmds.extend([[tmp/'ww'],[tmp/'ww','--narrow']])
            for cmd in cmds:
                answer=tmp/(name+'.sol')
                solve(cmd,inp,answer)
                assert answer.read_text().split()==target.read_text().split()
            if name=='ww':
                other=tmp/'intervals.sol'
                solve([tmp/'ww','--intervals'],inp,other)
                subprocess.run([*PY,C/'planww.py',inp,other,'--method','vertices'],check=True)
            for mode in ['permissions','vertices','stream','intervals']:
                subprocess.run([*PY,C/'planww.py',inp,answer,'--method',mode],check=True)
        inp=EX/'signed.in'
        for cmd in [[*PY,C/'exact.py'],[tmp/'main'],[tmp/'main','--direct']]:
            answer=tmp/'signed.sol'
            solve(cmd,inp,answer)
            def primal(sol):
                rows=sol.read_text().splitlines()
                return rows[0].split()[:2],[line.split() for line in rows[1:3]]
            assert primal(answer)==primal(EX/'signed.sol')
            subprocess.run([*PY,C/'proofcheck.py',inp,answer],check=True)
            subprocess.run([*PY,C/'prefixcheck.py',inp,answer],check=True)
        for name in ['signed.sol','signed-cpp.sol']:
            subprocess.run([*PY,C/'proofcheck.py',inp,EX/name],check=True)
        answer=tmp/'lots.json'
        solve([*PY,C/'lots.py'],EX/'lots.in',answer)
        assert json.loads(answer.read_text())==json.loads((EX/'lots.json').read_text())
        subprocess.run([*PY,C/'checklots.py',EX/'lots.in',answer],check=True)
        subprocess.run([*PY,C/'prefixcheck.py',EX/'lots.in',answer],check=True)
    print('PASS demos')
if __name__=='__main__': main()
