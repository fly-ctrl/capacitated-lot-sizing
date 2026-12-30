#!/usr/bin/env python3
"""Certificate scope and strict CLI contracts. No third-party imports."""
from collections import Counter
import json
from subprocess import run
import sys
import checklots
import proofcheck
import planww
import prefixcheck

if not __debug__:
    raise RuntimeError("Keep assertions enabled")
stats = Counter()


def rejected(fn, *args):
    try:
        fn(*args)
    except ValueError:
        stats['invalid_certificates_or_prefixes'] += 1
    else:
        raise AssertionError((fn, args))


def certificates():
    # Each check distinguishes its advertised claim from a stronger one.
    clock = 'clock 2 1\n0 1 1\n0 1 2\n'
    out = '2 2 1\n1 2\n0 1\n0 1 2\n'
    forged = out.replace('\n1 2\n', '\n999 2\n')
    assert prefixcheck.verify(clock, out) == (2, 2)
    assert proofcheck.verify(clock, forged) == (2, 2, 1)
    rejected(prefixcheck.verify, clock, forged)
    lots = '2 1\n1 0 1\n1 0 2\n'
    obj = dict(k=2, setup=[1, 3], production=[1, 1], cover=[[0, 1, 2]])
    assert prefixcheck.verify(lots, json.dumps(obj)) == (2, 3)
    forged = json.dumps(dict(obj, setup=[999, 3]))
    assert checklots.verify(lots, forged) == (2, 3)
    rejected(prefixcheck.verify, lots, forged)
    stats['terminal_only_examples'] = 2
    for change in (dict(k=True), dict(setup=[True, 3]), dict(setup='13'),
                   dict(production="11"), dict(production=[1.0, 1]),
                   dict(cover=[[0, 1, True]]), dict(cover=[[True, 1, 2]]),
                   dict(cover={}), dict(cover=[[0, 1]]),
                   dict(extra=1), dict(cover=[[0, 1, 1]])):
        rejected(checklots.verify, lots, json.dumps(dict(obj, **change)))
    rejected(checklots.verify, lots, '{"k":0,' + json.dumps(obj)[1:])
    for answer in ('{"k":1,"setup":[true],"production":[true],"cover":[[0,0,true]]}',
                   '{"k":1,"setup":"1","production":"1","cover":[[0,0,1]]}',
                   '{"k":0,"k":1,"setup":["1"],"production":[1],"cover":[[0,0,1]]}'):
        rejected(checklots.verify, '1 1 1 0 1', answer)
    ww = '2 1\n1 0 1 0 0 1\n1 0 2 0 0 1\n'
    for method in ('permissions', 'intervals', 'vertices', 'stream'):
        planww.verify(*planww.parse(ww), ([1, 3], [1, 1]), method)
        rejected(planww.verify, *planww.parse(ww), ([999, 3], [1, 1]), method)
    for raw, valid in [('0 1', '{"k":0,"setup":[],"production":[],"cover":[]}'),
                       ('1 1 2 0 1', '{"k":0,"setup":[],"production":[],"cover":[]}'),
                       ('jobs 0 3', '0 0 0'), ('stock 1 1 0\n0 -1 1', '0 0 0')]:
        assert prefixcheck.verify(raw, valid) == (0, 0)
        stats['empty_or_infeasible'] += 1


def syntax(frontier, short, ww):
    for program, cases in (
        (frontier, ['clock 1 1\n0+1 3', 'clock 1 1\n0 1-3', 'jobs 1 2 0 1 2.0',
                    'stock 0 1 -9223372036854775808', 'clock 0 9223372036854775808']),
        (short, ['clock 1 3 2 0+3 1', 'lots 1 3 2 0 2+3', 'clock 0 1 -9223372036854775808']),
        (ww, ['1+2\n1 0 1 2 3 1', '1 2\n1 0 1 2 3+1', '1 2 1 0 0 0 0 9223372036854775807',
              '2 1 2 0 0 0 0 0 1 0 0 1 0 0', '1 2 0 0 0 0 0 -9223372036854775808',
              '1 2\n1 0 1 2 3 1xyz'])):
        for raw in cases:
            result = run([program], input=raw, text=True, capture_output=True)
            assert result.returncode == 1 and result.stderr, (program, raw, result)
            stats['invalid_cli'] += 1
    for program, raw in ((ww,'1 +2\r\n+1\t+0 1 2 3 1'), (short,'clock 0 1 0'),
                         (frontier,'clock 1 2\n-2 0 -3')):
        result = run([program], input=raw, text=True, capture_output=True)
        assert result.returncode == 0
        stats['valid_no_trailing_newline'] += 1


if __name__ == '__main__':
    certificates()
    syntax(*sys.argv[1:4])
    print(json.dumps(dict(stats), sort_keys=True))
