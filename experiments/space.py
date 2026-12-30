#!/usr/bin/env python3
"""Build a separate copy of the frozen persistent-tree header, never a timing run."""
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory
import os
import sys

base = Path(__file__).resolve().parent
with TemporaryDirectory() as root:
    src = (base/'legacy'/'quota_curve.hpp').read_text()
    assert src.count('struct Node {') == 1 and src.count('class Curve {') == 1
    src=src.replace('class Curve {','class Curve {\npublic:')
    src=src.replace('struct Node {', '''
struct Record {
    inline static std::uint64_t made=0, high=0, live=0;
    Record() { ++made; high=std::max(high,++live); }
    ~Record() { --live; }
    Record(const Record&)=delete;
    Record& operator=(const Record&)=delete;
};
struct Node {
    Record record;
    mutable bool marked=false;
    mutable std::uint64_t ones=0,runs=0;
''')
    (Path(root)/'generated.hpp').write_text(src)
    exe = Path(root)/'space'
    run([os.environ.get('CXX','c++'),'-std=c++20','-O3','-Wall','-Wextra','-Werror',
         '-I',root,base/'space.cpp','-o',exe],check=True)
    run([exe,*sys.argv[1:]],check=True)
