#!/usr/bin/env python3
"""Pack the source inventory, a pure TeX distribution and the preprint, offline."""
import argparse
from hashlib import sha256
from pathlib import Path, PurePosixPath
import stat
import zipfile
from verify import ROOT, MANIFEST, DOCS, FOLDERS, IGNORE, article, check, evidence
from verify import index, local_links, logical_files, verify_index

NAME = 'capacitated-lot-sizing'
VERSION = 'v1.0.0'
BASE = NAME + '-' + VERSION
STAMP = (2026, 12, 30, 0, 0, 0)

def archive(path, files):
    # Store without compression to avoid depending on a particular zlib release.
    check(len(files)==len({p.casefold() for p in files}), 'case collision')
    with zipfile.ZipFile(path, 'x', compression=zipfile.ZIP_STORED) as z:
        for name, p in sorted(files.items()):
            key=PurePosixPath(name)
            check(not key.is_absolute() and '..' not in key.parts and '\\' not in name
                  and name.isascii() and name.isprintable() and key.as_posix()==name, name)
            entry=zipfile.ZipInfo(name, STAMP)
            entry.create_system=3
            entry.external_attr=(stat.S_IFREG | 0o644) << 16
            z.writestr(entry, p.read_bytes())
    with zipfile.ZipFile(path) as z:
        check(z.namelist()==sorted(files) and z.testzip() is None, path.name)
        for name, p in files.items():
            check(z.read(name)==p.read_bytes(),name)
    print('PASS',path.name,len(files),'members')

def main():
    if not __debug__: raise RuntimeError('Keep Python assertions enabled')
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('destination',type=Path)
    ap.add_argument('--refresh-manifest', action='store_true',
                    help='maintainer action after reviewing changes to release files')
    args=ap.parse_args()
    out=args.destination.resolve()
    if out.is_relative_to(ROOT) or (out.exists() and any(out.iterdir())):
        ap.error('choose an empty destination outside the source tree')
    check((ROOT/'VERSION').read_text().strip()==VERSION,'version')
    other={p.name for p in ROOT.iterdir()}-set(DOCS+FOLDERS)-IGNORE-{MANIFEST,'.git'}
    check(not other, ('review unexpected top-level entries',sorted(other)))
    manifest=ROOT/MANIFEST
    check(not manifest.is_symlink(),'unexpected manifest symlink')
    if not args.refresh_manifest:
        verify_index()
    print('checked',evidence(),'local links',local_links())
    if args.refresh_manifest:
        manifest.write_bytes(index().encode())
    verify_index()
    source={BASE+'/'+p.relative_to(ROOT).as_posix():p for p in [manifest,*logical_files()]}
    tex={p.name:p for p in article.P.glob('*.tex')}
    for name in [*(g+'.pdf' for g in article.FIGS),'bitstream-vera-license.txt']:
        tex['assets/'+name]=article.P/'assets'/name
    tex["LICENSE.txt"]=article.P/"LICENSE.txt"
    tex["CC-BY-4.0.txt"]=article.P/"CC-BY-4.0.txt"
    check('measurements.tex'  in tex and 'lot-sizing.tex' in tex,'article inputs')
    out.mkdir(exist_ok=True,parents=True)
    archive(out/(BASE+'.zip'),source)
    archive(out/(BASE+'-latex.zip'),tex)
    (out/'lot-sizing.pdf').write_bytes((ROOT/'output/pdf/lot-sizing.pdf').read_bytes())
    inventory=''.join(f'{sha256(p.read_bytes()).hexdigest()}  {p.name}\n' for p in sorted(out.iterdir()))
    (out/'SHA256SUMS').write_bytes(inventory.encode('ascii'))
    print(inventory,end='')
    verify_index()

if __name__=='__main__': main()
