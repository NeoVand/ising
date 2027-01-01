"""Error plot for the proof note. Called by build.py."""
from reportlab.pdfgen.canvas import Canvas
from reportlab.lib.colors import HexColor
from math import log10,log
from pathlib import Path

def plot(out):
    c=Canvas(str(out/'errors.pdf'),pagesize=(454,172))
    ink,green,amber='#17394d','#098374','#be6316'
    def label(x,y,t,sz=9,col=ink,bold=False):
        c.setFillColor(HexColor(col))
        c.setFont('Helvetica-Bold' if bold else 'Helvetica',sz)
        c.drawString(x,y,t)
    label(1,155,'Absolute pressure error on a side-three cube',11,ink,True)
    def X(l):return 67+(l+13)*33
    def mark(j,x,y):
        col=(ink,amber,green)[j]
        c.setFillColor(HexColor(col))
        if j==0:c.rect(x-2.9,y-2.9,5.8,5.8,fill=1,stroke=0)
        if j==1:
            c.setStrokeColor(HexColor(col))
            c.setLineWidth(1.9)
            c.line(x,y-4.4,x,y+4.4)
        if j==2:c.circle(x,y,3.4,stroke=0,fill=1)
    for j,(x,t) in enumerate([(6,'Periodic'),(115,'Bound on the average'),(308,'Eight-sector average')]):
        mark(j,x,137)
        label(x+9,134,t)
    for l in range(-13,-1):
        c.setLineWidth(.45)
        c.setStrokeColor(HexColor('#d7dfe4'))
        c.line(X(l),24,X(l),120)
        label(X(l)-10,9,'1e%d'%l,8)
    r=[]
    for ln in Path(__file__).with_name('benchmark.txt').read_text().splitlines()[:4]:
        a,b,q,m,l,h,e,f,g,k=map(float,ln.split())
        r.append((log(a/b)/2,[max(g,k),48*q*q/27,max(abs(e),abs(f))]))
    for i,(K,vals) in enumerate(sorted(r)):
        y=111-25*i
        label(1,y-3,'K=%.4f'%K,9)
        c.setLineWidth(1)
        c.setStrokeColor(HexColor('#9cb6bf'))
        xx=[X(log10(v)) for v in vals]
        c.line(min(xx),y,max(xx),y)
        for j,x in enumerate(xx):mark(j,x,y)
    c.showPage()
    c.save()
