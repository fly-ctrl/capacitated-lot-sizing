"""Three deterministic vector illustrations for the research paper."""
from math import cos, sin, pi, atan2
from pathlib import Path
import os
import sys
if __name__ == '__main__':
    os.environ['SOURCE_DATE_EPOCH'] = '1798588800'
    os.environ['TZ'] = 'UTC'
from reportlab.pdfgen.canvas import Canvas
from reportlab.lib.colors import HexColor
from reportlab.pdfbase import pdfmetrics
from reportlab.pdfbase.ttfonts import TTFont
import reportlab
for family,file in [('V','Vera'),('Vb','VeraBd'),('Vi','VeraIt')]:
    pdfmetrics.registerFont(TTFont(family,str(Path(reportlab.__file__).parent/'fonts'/(file+'.ttf'))))

ink,ash,rule,dim,sea,shade,rust,sand=map(HexColor,
    ('#152D43','#4C6572','#BDCED4','#F0F5F5','#00665F','#C0E0DB','#9B4618','#F5DCC5'))
W=436

class Plot:
    def __init__(self,out,name,height):
        self.c=Canvas(str(out/(name+'.pdf')),pagesize=(W,height),invariant=1,pageCompression=1,initialFontName='V')
        self.c.setTitle(name.capitalize())
        self.c.setAuthor('AI-authored by OpenAI Codex')
    def label(self,x,y,t,clr=ink,pt=9,face='V',align='c'):
        c=self.c
        c.setFillColor(clr)
        c.setFont(face,pt)
        {'c':c.drawCentredString,'l':c.drawString,'r':c.drawRightString}[align](x,y,t)
    def line(self,x,y,X,Y,col=ash,w=.65,dash=None):
        c=self.c
        c.setLineWidth(w)
        c.setStrokeColor(col)
        if dash: c.setDash(dash)
        c.line(x,y,X,Y)
        c.setDash([])
    def arrow(self,x,y,X,Y,col,dy=0):
        c=self.c
        c.setStrokeColor(col)
        c.setLineWidth(.95)
        if dy:
            c.bezier(x,y,x,y+dy,X,Y+dy,X,Y)
            a=-pi/2 if dy>0 else pi/2
        else:
            c.line(x,y,X,Y)
            a=atan2(Y-y,X-x)
        for angle in (a-.53,a+.53):
            c.line(X,Y,X-4*cos(angle),Y-4*sin(angle))
    def fill(self,x,y,w,h,color):
        self.c.setFillColor(color)
        self.c.rect(x,y,w,h,stroke=0,fill=1)
    def dot(self,x,y,r,col):
        self.c.setFillColor(col)
        self.c.circle(x,y,r,stroke=0,fill=1)
    def save(self):
        self.c.showPage()
        self.c.save()

def update(out):
    p=Plot(out,'update',222)
    def x(t): return 93+31*t
    def row(y,tag,subtitle,labels):
        p.label(0,y+9,tag,ink,9,'Vb','l')
        p.label(0,y-3,subtitle,ash,8,'V','l')
        p.line(x(0),y,x(11),y,ash,.6)
        for t,l in labels:
            p.line(x(t),y,x(t),y-3,ash,.6)
            p.label(x(t),y-12,str(l),ash,8.4)
    def density(y,a,b,col,fade):
        p.fill(x(a),y+.3,x(b)-x(a),11,fade)
        p.line(x(a),y+11.3,x(b),y+11.3,col,1)
        for t in (a,b): p.line(x(t),y+.3,x(t),y+11.3,col,.6)
    def atom(y,a,m,col):
        p.line(x(a),y,x(a),y+18,col,1.15)
        p.dot(x(a),y+18,2.6 if m==1 else 3.35,col)
        p.label(x(a)+6,y+15.3,str(m),col,8.7,'Vb','l')
    row(197,'1   Split','fee = 3.5',[(0,0),(2.5,'2.5'),(4,4),(5,5),(8,8)])
    density(197,0,2.5,sea,shade)
    density(197,2.5,4,rust,sand)
    atom(197,0,1,sea)
    atom(197,5,2,rust)
    p.line(x(2.5),195,x(2.5),220,ink,.7,[2,2])
    p.label(x(8),203,'old limit',ash,8.5)
    p.line(x(8),198,x(8),201,ash)
    p.arrow(x(3.25),179,x(7.25),179,rust)
    p.label(x(5.25),168,'excess moves by 4',rust,8.5)
    row(135,'2   Lift','one batch',[(0,0),(1,1),(2.5,'2.5'),(5,5),(6.5,'6.5'),(8,8),(9,9)])
    density(135,0,2.5,sea,shade)
    density(135,6.5,8,rust,sand)
    atom(135,0,1,sea)
    atom(135,9,2,rust)
    p.line(x(1),135,x(1),148,sea,.7,[2,2])
    p.line(x(5),135,x(5),158,ink,.7,[2,2])
    p.label(x(5)+5,149,'demand',ash,8,'V','l')
    p.arrow(x(.5),117,x(8.5),117,sea)
    p.label(x(.5)-5,114,'+8',sea,8.5,'V','r')
    p.arrow(x(1.75),105,x(5.75),105,sea)
    p.label(x(1.75)-5,102,'+4',sea,8.5,'V','r')
    row(74,'3   Fold','before clipping',[(0,0),(5,5),(6.5,'6.5'),(8,8),(9,9)])
    density(74,5,6.5,sea,shade)
    density(74,6.5,8,rust,sand)
    density(74,8,9,sea,shade)
    atom(74,8,1,sea)
    atom(74,9,2,rust)
    p.line(x(9),72,x(9),96,ink,.65,[2,2])
    p.label(x(9)+7,77,'discard',rust,8.3,'V','l')
    p.label(x(2.2),79,'fold charge = 5.5',ash,8.5)
    row(16,'4   Rebase','new origin at 5',[(0,0),(1.5,'1.5'),(3,3),(4,4)])
    density(16,0,1.5,sea,shade)
    density(16,1.5,3,rust,sand)
    density(16,3,4,sea,shade)
    atom(16,3,1,sea)
    p.arrow(x(5),54,x(0),34,ash)
    p.label(x(7.3),24,'new stock ranges from 0 to 4',ash,8.5)
    p.save()

def pieces(out):
    p=Plot(out,'pieces',126)
    a,b,c=90,180,294
    d=430
    def seg(x,X,y,col,fill,t):
        p.fill(x,y,X-x,15,fill)
        p.line(x,y,X,y,col,.7)
        p.line(x,y+15,X,y+15,col,.7)
        p.label((x+X)/2,y+4.2,t,col,9,'Vb')
    p.label(0,96,'Old argument',ink,9,'Vb','l')
    p.label(0,18,'New stock',ink,9,'Vb','l')
    seg(a,b,92,rust,sand,'low')
    seg(b,c,92,ash,dim,'discarded gap')
    seg(c,d,92,sea,shade,'high')
    for x,t,fn in [(a,'0','V'),(b,'low end','Vi'),(c,'high start','Vi'),(d,'q','Vi')]:
        p.label(x,113,t,ink,10,fn)
    mid=a+d-c
    last=mid+b-a
    p.arrow((c+d)/2,88,(a+mid)/2,36,sea)
    p.arrow((a+b)/2,88,(mid+last)/2,36,rust)
    seg(a,mid,14,sea,shade,'high')
    seg(mid,last,14,rust,sand,'low')
    p.label(a,2,'0',ink,9)
    p.label(mid,2,'wrap',ink,9,'Vi')
    p.label(last,2,"Z'",ink,10,'Vi')
    p.label(d,20,'retained length',ash,8.5,'V','r')
    p.save()

def boxes(out):
    p=Plot(out,'boxes',152)
    p.label(0,139,'A   A box in three coordinates',ink,9,'Vb','l')
    p.label(224,139,'B   Two possible orders',ink,9,'Vb','l')
    p.line(210,0,210,149,rule)
    for i,perm in enumerate([2,0,1]):
        y=103-i*36
        p.label(3,y-2,'x',ink,10,'Vi','l')
        p.label(9,y-4,str(i+1),ink,7,'V','l')
        p.line(22,y,193,y,rule)
        for j in range(3):
            x=50+j*57
            p.fill(x-14,y-6,28,12,shade if perm==j else dim)
            p.line(x-14,y-6,x-14,y+6,rust,.9)
            p.line(x+14,y-6,x+14,y+6,rust,.9)
            if i==0: p.label(x,y+13,str(4*(j+1)),ash,8)
            if perm==j: p.dot(x,y,2.8,sea)
    p.label(105,4,'units of the box radius',ash,8.5)
    left,base=279,18
    p.line(left,base,left+116,base)
    p.line(left,base,left,base+108)
    p.label(left+121,base-2,'x',ink,10,'Vi')
    p.label(left+125,base-5,'1',ink,7)
    p.label(left-5,base+107,'x',ink,10,'Vi','r')
    p.label(left-3,base+104,'2',ink,7)
    for u,v in [(28,80),(80,28)]:
        x,y=left+u,base+v
        p.fill(x-13,y-13,26,26,shade)
        for d in (-13,13):
            p.line(x+d,y-13,x+d,y+13,rust,1)
            p.line(x-13,y+d,x+13,y+d,rust,1)
        p.dot(x,y,2.7,sea)
    for d,t in [(28,'4'),(80,'8')]:
        p.label(left+d,base-12,t,ash,8)
        p.label(left-6,base+d-3,t,ash,8,'V','r')
    p.save()

if __name__=='__main__':
    target=Path(sys.argv[1])
    target.mkdir(parents=True,exist_ok=True)
    for draw in (update,pieces,boxes): draw(target)

