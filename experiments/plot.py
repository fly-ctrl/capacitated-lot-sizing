#!/usr/bin/env python3
"""Generate the two static figures for REPORT.md, from the archived CSV medians."""
import argparse
import csv
from io import BytesIO
import math
from pathlib import Path

from reportlab.lib.colors import HexColor
from reportlab.pdfgen import canvas
import pypdfium2

BASE = Path(__file__).resolve().parents[1]
INK, MUTED, RULE = "#142F46", "#425A6D", "#D9E4E8"
STYLE = {"mixed":("#00766F",0),"narrow":("#BD4A16",1),"plain":("#00766F",0),
         "avl":("#BD4A16",1),"list":("#484699",2)}
W, H = 770, 520

def figure(directory, name, families, methods, title, note, out):
    with (BASE / "evidence" / directory / "summary.csv").open() as fp:
        data = list(csv.DictReader(fp))
    pdf = BytesIO()
    c = canvas.Canvas(pdf, pagesize=(W,H), invariant=1)
    def label(x,y,s,size=10,face="Helvetica",color=MUTED,align="left"):
        c.setFillColor(HexColor(color))
        c.setFont(face,size)
        {"left":c.drawString,"mid":c.drawCentredString,"right":c.drawRightString}[align](x,H-y,s)
    def line(x0,y0,x1,y1,color=RULE,weight=.6,dash=()):
        c.setStrokeColor(HexColor(color)); c.setLineWidth(weight)
        c.setDash(list(dash))
        c.line(x0,H-y0,x1,H-y1)
        c.setDash()
    def symbol(x,y,k):
        col,t = STYLE[k]
        c.setStrokeColor(HexColor(col))
        c.setLineWidth(1.45)
        y = H-y
        c.setFillColorRGB(1,1,1)
        if t==0:
            c.circle(x,y,3,fill=1)
        elif t==1:
            c.rect(x-2.3,y-2.3,4.6,4.6,fill=1)
        else:
            c.line(x-3.3,y,x+3.3,y); c.line(x,y-3.3,x,y+3.3)
    def connect(x,y,a,b,k):
        color,t = STYLE[k]
        line(x,y,a,b,color,1.7,[(),(5,2.5),(1.4,2.2)][t])
    label(20,26,title,16,"Helvetica-Bold",INK)
    label(20,44,note,10)
    for j,k in enumerate(methods):
        x = W-10-(len(methods)-j)*88
        connect(x,21,x+21,21,k); symbol(x+10.5,21,k)
        label(x+27,25,k,11,"Helvetica-Bold",STYLE[k][0])
    for j,(fam,explain) in enumerate(families):
        top = 69+j*219
        label(20,top,fam,12,"Helvetica-Bold",INK)
        label(111,top,explain,10)
        group = [r for r in data if r["family"]==fam and r["method"] in methods]
        ns = sorted(set(int(r["n"]) for r in group))
        for col,(measure,unit,mul) in enumerate([("median_sec","Solve time (ms)",1000),
                                                ("median_MiB","Peak RSS (MiB)",1)]):
            x0,x1 = 56+col*384,351+col*384
            y0,y1 = top+35,top+179
            label(x0,top+22,unit,10.5,"Helvetica-Bold",MUTED)
            ticks = ([.01,.1,1,10,100,1000] if name=="ww" or j==0 else [.1,1,10,100,1000,10000]) if not col else [1,4,16,64,256]
            def scale(v,lo,hi):
                return math.log(v/lo)/math.log(hi/lo)
            def px(x): return x0+(x1-x0)*scale(x,ns[0],ns[-1])
            def py(y): return y1-(y1-y0)*scale(y,ticks[0],ticks[-1])
            for t in ticks:
                line(x0,py(t),x1,py(t))
                label(x0-9,py(t)+3.5,f"{t:,g}",9.5,align="right")
            for n in ns:
                label(px(n),y1+16,f"{n:,}",9.1,align="mid")
            for method in methods:
                points = sorted((int(r["n"]),mul*float(r[measure])) for r in group if r["method"]==method)
                assert len(points)>=3 and all(ticks[0] <= y <= ticks[-1] for _,y in points)
                pts = [(px(x),py(y)) for x,y in points]
                for (x,y),(a,b) in zip(pts,pts[1:]): connect(x,y,a,b,method)
                for x,y in pts: symbol(x,y,method)
    line(20,494,W-20,494)
    label(20,510,"Horizontal axis   /   number of periods, n",10,"Helvetica-Bold",MUTED)
    label(W-20,510,"Log scales on both axes. Each marker is the median of five separate processes.",9.5,align="right")
    c.showPage(); c.save()
    doc = pypdfium2.PdfDocument(pdf.getvalue())
    page = doc[0]
    page.render(scale=2.4).to_pil().convert("RGB").save(out / (name+".png"), optimize=True)
    doc.close()

if __name__ == "__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("destination",type=Path)
    out=p.parse_args().destination
    out.mkdir(parents=True,exist_ok=True)
    figure("ww","ww",[("shelf","Random fees and demands, storage at most half a batch."),
                      ("fan","Rising fees, unit demand and storage one unit short of a batch.")],
           ["mixed","narrow"],"Lot sizing with storage below one batch",
           "Both methods return all prefix costs and one production plan.",out)
    figure("performance","clock",[("triangle","Rising weights and releases. The list series ends at 8,192."),
                                ("mix","Random replenishment and weights, fixed width of 64 batch sizes plus 143.")],
           ["plain","avl","list"],"Equal charges under replenishment",
           "All methods return prefix rewards and a plan. None emits prices.",out)
