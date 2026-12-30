#!/usr/bin/env python3
"""Optional PDF layout smoke check. Requires pdfplumber. Does not replace visual review."""
from pathlib import Path
from hashlib import sha256
import argparse
import json
import pdfplumber

if __name__=='__main__':
    if not __debug__: raise RuntimeError('Keep Python assertions enabled')
    p=argparse.ArgumentParser()
    p.add_argument('paper',type=Path)
    a=p.parse_args()
    with pdfplumber.open(a.paper) as pdf:
        pages=[]
        urls=set()
        assert pdf.pages
        for i,page in enumerate(pdf.pages,1):
            chars=[c for c in page.chars if c['text'].strip()]
            text=page.extract_text()
            assert len(chars)>900 and '??' not in text and '\ufffd' not in text, (i,len(chars))
            assert all('(cid:' not in c['text'] for c in chars)
            margins=[min(c['x0'] for c in chars),page.width-max(c['x1'] for c in chars),
                     min(c['top'] for c in chars),page.height-max(c['bottom'] for c in chars)]
            assert min(margins[:2])>=72 and min(margins[2:])>=30,(i,margins)
            assert text.strip().split()[-1]==str(i)
            urls.update(link['uri'] for link in page.hyperlinks)
            pages.append(dict(page=i,visible_characters=len(chars),
                              margins_pt=[round(x,2) for x in margins],annotations=len(page.annots)))
        assert all(u.startswith("https://") for u in urls)
        report=dict(bytes=a.paper.stat().st_size,sha256=sha256(a.paper.read_bytes()).hexdigest(),
                    left_right_top_bottom=True,page_count=len(pages),
                    distinct_external_links=len(urls),pages=pages)
    print(json.dumps(report,indent=2))
