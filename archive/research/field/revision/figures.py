# /// script
# dependencies = ["matplotlib>=3.9","numpy>=2.0","reportlab>=4"]
# ///
"""All figures are vector drawings derived from lattice coordinates or the sector CSV."""
from pathlib import Path
from math import cos,sin,pi,atan2
import numpy as np
import matplotlib
matplotlib.use('Agg')
from matplotlib import pyplot as plt, font_manager as fm
from reportlab.pdfgen import canvas
from reportlab.lib.colors import HexColor
from reportlab.pdfbase import pdfmetrics as pm
from reportlab.pdfbase.ttfonts import TTFont
here=Path(__file__).resolve().parent
out=here/'figures'
out.mkdir(exist_ok=True)
# Arial is used at print scale where installed. Liberation Sans is a metric-compatible fallback.
font='DejaVu Sans'
installed=[f.name for f in fm.fontManager.ttflist]
for candidate in ['Arial','Liberation Sans']:
    if candidate in installed:font=candidate;break
for name,kind,style in [('Text','normal','normal'),('Bold','bold','normal'),('Math','normal','normal'),('MathI','normal','italic')]:
    pm.registerFont(TTFont(name,fm.findfont(fm.FontProperties(family=font,weight=kind,style=style))))
ink='#191C20'; teal='#195997'; gold='#D54D1E'; azure='#D54D1E'; plum='#22252B'
gray='#4B5057'; light='#D9DDE0'; grid='#CBD0D3'; dark='#282B30'
white='#FFFFFF'; ochre='#A23613'
W=460
def start(file,title,height):
    global c
    c=canvas.Canvas(str(out/(file+'.pdf')),pagesize=(W,height),invariant=1,initialFontName='Text',initialFontSize=7)
    c.setTitle(title); c.setCreator('Lattice coordinates and sector data')
    c.setLineCap(1); c.setLineJoin(1)
def end(): c.save()
def pen(col,w=.8,dash=()):
    c.setStrokeColor(HexColor(col)); c.setLineWidth(w); c.setDash(dash)
def line(pts,col=gray,w=.8,dash=(),fill=None):
    pen(col,w,dash)
    p=c.beginPath()
    p.moveTo(*pts[0])
    for q in pts[1:]:p.lineTo(*q)
    if fill:
        p.close()
        c.setFillColor(HexColor(fill))
    c.drawPath(p,stroke=1 if w>0 else 0,fill=1 if fill else 0)
def dot(pt,col,r=2,edge=white,w=.75):
    c.setFillColor(HexColor(col));pen(edge,w)
    c.circle(*pt,r,fill=1,stroke=int(w>0))
def txt(x,y,s,sz=9,col=ink,f='Text',a='center',ang=0):
    c.saveState();c.translate(x,y);c.rotate(ang);c.setFont(f,min(sz,7.15) if f!="Bold" else sz);c.setFillColor(HexColor(col))
    {'left':c.drawString,'center':c.drawCentredString,'right':c.drawRightString}[a](0,0,s)
    c.restoreState()
def panel(x,y,a,s):
    txt(x,y,a,8.35,ink,'Bold','left')
def arrow(a,b,col=ink,w=1.05,s=5,dash=()):
    x,y=b; th=atan2(y-a[1],x-a[0])
    line([a,b],col,w,dash)
    p=[(x-s*cos(th+t),y-s*sin(th+t)) for t in [-.46,.46]]
    line([b,*p],col,.1,fill=col)
def axon():
    start('shift','An axial seam translated by a lattice vector',242)
    panel(3,226,'a','One shifted cell')
    panel(239,226,'b','Two periods in the lift')
    
    def pt(i,j,k):
        return (102+i*17.4-j*11,42+i*5.2+j*7.1+k*17.4)
    # Unit cells, viewed along an oblique projection. Lattice sites are distinct.
    def plane(z,bg):
        def q(i,j):return pt(i,j,z)
        line([q(-2.5,-2.5),q(3.5,-2.5),q(3.5,3.5),q(-2.5,3.5)],grid,.55,fill=bg)
        for i in range(-2,4):
            for a,b in [(q(i,-2),q(i,3)),(q(-2,i),q(3,i))]:line([a,b],grid,.42)
            for j in range(-2,4):dot(q(i,j),gray,1.38,bg,.32)
    plane(0,'#F6F7F8')
    for i,j in [(-2.5,-2.5),(3.5,-2.5),(3.5,3.5),(-2.5,3.5)]:
        line([pt(i,j,0),pt(i,j,6)],'#B9BEC3',.65,[2,2.5])
    plane(6,'#F6F7F8')
    route=[(0,0,0),(0,0,1),(1,0,1),(1,0,2),(1,0,3),(1,1,3),(1,1,4),(2,1,4),(2,1,5),(2,1,6)]
    pts=[pt(*v) for v in route]
    line([pts[0],pt(0,0,6)],gray,.85,[2,2])
    line(pts,white,5.5);line(pts,teal,1.9)
    for q in pts[1:-1]:dot(q,teal,1.95,white,.5)
    for q in [pts[0],pts[-1]]:dot(q,gold,3,white,1.1)
    a=pt(0,0,6); b=pts[-1]
    dot(a,white,2,gray,.8)
    arrow((a[0]-3,a[1]+4),(b[0]-3,b[1]+4),ochre,1.25,4.6)
    txt(104,164,'w',12,ochre,'MathI')
    line([(b[0]+4,b[1]+4),(148,196),(166,196)],gray,.65)
    txt(169,193,'(w, n)',11,ink,'MathI','left')
    line([(pts[0][0]+4,pts[0][1]),(158,30),(170,30)],gray,.65)
    txt(172,27,'(0, 0)',10.5,ink,'Math','left')
    txt(26,92,'n',11,ink,'MathI')
    line([(34,46),(34,150)],dark,.75)
    for y in [46,150]:line([(31,y),(37,y)],dark,.75)
    # x_1,t projection, x_2 suppressed.
    def p(x,t):return (300+19*x,29+14*t)
    for k,color in [(0,'#F3F4F5'),(1,'#F3F4F5')]:
        l=2*k;h=6*k
        line([p(l-2,h),p(l+2,h),p(l+4,h+6),p(l,h+6)],grid,.6,fill=color)
    for j in range(13):
        left=j/3-2;right=j/3+2
        line([p(left,j),p(right,j)],grid,.48)
        for i in range(-2,7):
            if left<=i<=right:dot(p(i,j),'#91AAB9',1.12,w=0)
    for k in range(3):
        l=2*k; h=6*k
        line([(256,p(l,h)[1]),(430,p(l,h)[1])],gray,.66,[2,3])
        txt(252,p(l,h)[1]-3,['0','n','2n'][k],10,ink,'MathI','right')
        txt(435,p(l,h)[1]-3,['0','w','2w'][k],10,ink,'MathI','left')
        if k:txt(440+4*(k-1),p(l,h)[1]-4.3,'1',5.3,ink,'Text','left')
    for k in range(2):
        pp=[p(i+2*k,t+6*k) for i,j,t in route]
        line(pp,white,5);line(pp,teal,1.9)
        for q in sorted(set(pp[1:-1])):dot(q,teal,1.95,white,.55)
        a,b=p(2*k+2.45,k*6),p(2*k+4.45,k*6+6)
        arrow(a,b,gray,.85,4.6)
        txt((a[0]+b[0])/2+11,(a[1]+b[1])/2-4,'d',11,gray,'MathI')
    for k in range(3):dot(p(2*k,6*k),gold,3,white,.85)
    txt(341,5,'Transverse coordinate',8.0,gray)
    end()
axon()

def cuts():
    start('cut','Three seam bonds, two pieces and a change of sources',141)
    c.translate(0,-27)
    for i,(x,title) in enumerate([(0,''),(158,''),(314,'')]):
        panel(x+1,156,chr(97+i),title)
        def p(u,t):return x+20+17*u,36+17*t
        for t in range(6):
            for u in range(7):
                if u<6:line([p(u,t),p(u+1,t)],light,.45)
                if t<5:line([p(u,t),p(u,t+1)],light,.45)
                dot(p(u,t),grid,1.05,w=0)
        # Three seam edges. The two cuts of an odd support can be in different pieces.
        low=[(4,0),(4,1),(5,1),(6,1),(6,0)]
        # Keep the through path in one component with the upper returning path.
        # Use upper ports 0 and 6, crossing port 4, with no overlaps between cut pieces.
        high=[(6,5),(6,4),(6,3),(5,3),(4,3),(3,3),(2,3),(1,3),(0,3),(0,4),(0,5)]
        # Overlapping bonds cancel modulo two, so use only a shared vertex.
        trunk=[(0,0),(0,1),(1,1),(1,2),(2,2),(2,3),(2,4),(3,4),(4,4),(4,5)]
        for j,seq in enumerate([high,trunk,low]):
            col=teal if j!=2 or i==2 else ink
            pts=[p(*v) for v in seq]
            line(pts,col,1.65)
            for v in pts:dot(v,col,1.65,white,.4)
        ports=[0,4,6]
        if i==0:
            for u in ports:
                for t,dt in [(0,-1),(5,1)]:
                    X,Y=p(u,t)
                    line([(X,Y),(X,Y+13*dt)],gold,2.45)
                    line([(X-3,Y+13*dt),(X+3,Y+13*dt)],gold,1.2)
        if i==2:
            for t in [0,5]:
                pts=[p(u,t) for u in range(7)]
                line(pts,white,5)
                line(pts[:5],plum,2.7)
                line(pts[:5],white,1.15)
                line(pts[4:],teal,1.65)
                for q in pts:dot(q,teal,1.65,white,.4)
        for u in ports:
            if i==2 and u:continue
            for t in [0,5]:
                dot(p(u,t),gold if i>0 else white,2.75,white if i>0 else gold,1.3)
        if i==2:
            txt(x+12,35,'u',7,ink,'MathI')
            txt(x+12,119,'v',7,ink,'MathI')
    for x in [149,305]:arrow((x-9,78),(x+4,78),dark,1,4.4)
    end()
cuts()

def links():
    start('links','Cone points and the starting point of a ring',218)
    panel(2,203,'a','Where a cluster can be cut')
    X,Y=19,149
    def xy(i,j):return X+16*i,Y+12.5*j
    # Nearest-neighbor path. Each step adds all vertices between the two heights.
    h=[0,0,1,1,2,1,1,0,-1,-1,-2,-1,0,0,1,2,2,1,1,0,-1,-1,0,0,1,1,0]
    path=[xy(0,h[0])]; points=[(0,h[0])]
    for i in range(1,len(h)):
        points.append((i,h[i-1]))
        if h[i]!=h[i-1]:points.append((i,h[i]))
    cps={z for z in points if all(abs(j-z[1])<=2*abs(i-z[0]) for i,j in points)}
    assert (13,0) in cps
    mid=xy(13,0)
    for sign in [-1,1]:
        w=sign*16*1.68
        color='#F1F4F7'
        line([mid,(mid[0]+w,mid[1]+42),(mid[0]+sign*216,mid[1]+42),(mid[0]+sign*216,mid[1]-42),(mid[0]+w,mid[1]-42)],teal,.25,fill=color)
    for i in range(27):
        for j in range(-3,4):dot(xy(i,j),grid,.7,w=0)
    line([xy(*z) for z in points],ink,1.25)
    for z in points:
        if z in cps:dot(xy(*z),gold,2.65,white,.9)
        else:dot(xy(*z),ink,1.35,white,.5)
    dot(mid,white,4.2,gold,.85);dot(mid,gold,2.1,w=0)
    txt(mid[0],mid[1]+11,'z',11,ink,'MathI')
    txt(437,201,'Cone point',8.2,gray,'Text','right');dot((395,203),gold,3.1,w=0)
    panel(2,86,'b','Which cuts remain free')
    # starts i=0,3,5,9; links of lengths 0,1,2,0,1,0,0,2,1,0,1,2
    history=[0,1,2,0,1,0,0,2,1,0,1,2]
    starts=[i for i in range(len(history)) if not any(i<=j and j-ell<i for j,ell in enumerate(history))]
    assert starts==[0,3,5,9]
    colors=[teal]*4
    def pos(i):return 14+36*i
    for k,l in enumerate(starts):
        u=(starts+[12])[k+1]; col=colors[k]
        line([(pos(l),30),(pos(u),30)],col,1)
        for i in range(l,u):
            x=pos(i+.5); y=30; j=history[i]
            dot((x,y),col,3.1)
            if j:
                b=pos(i-j+.5)
                path=c.beginPath(); path.moveTo(x,y+6)
                path.curveTo(x,y+j*17+9,b,y+j*17+9,b,y+7)
                pen(col,.75);c.drawPath(path)
                arrow((b,y+10),(b,y+6),col,1,3.3)
        txt((pos(l)+pos(u))/2-1.5,7,'B',7,ink,'MathI')
        txt((pos(l)+pos(u))/2+2.5,5.6,str(k+1),5.4,ink,'Text')
    for k in starts+[12]:line([(pos(k),19),(pos(k),71)],gold,.65,[2,2])
    txt(443,87,'Free cut',8.2,gray,'Text','right');line([(411,86),(411,94)],gold,1,[2,2])
    end()
links()


plt.rcParams.update({'font.family':font,'font.size':7,'mathtext.fontset':'custom',
    'mathtext.rm':font,'mathtext.it':font+':italic','mathtext.bf':font+':bold',
    'pdf.fonttype':42,'text.color':ink,'axes.labelcolor':ink,'axes.linewidth':.55,
    'axes.spines.top':False,'axes.spines.right':False,'axes.edgecolor':ink,
    'xtick.color':ink,'ytick.color':ink,'xtick.major.size':2.2,'ytick.major.size':2.2,
    'xtick.major.pad':2.3,'ytick.major.pad':2.3,'xtick.major.width':.55,'ytick.major.width':.55,
    'xtick.minor.visible':False,'ytick.minor.visible':False,'axes.labelpad':2.4})
def letter(ax,s,off=-.19):
    ax.text(off,1.056,s,transform=ax.transAxes,va='baseline',fontweight='bold',fontsize=8.3)
def finish(fig,name,title):
    fig.savefig(out/(name+'.pdf'),metadata={'CreationDate':None,'Title':title})
    plt.close(fig)
def modes():
    obs=np.atleast_1d(np.genfromtxt(here/'layers'/'diagnostics.csv',delimiter=',',names=True))
    fig,axs=plt.subplots(2,3,figsize=(6.38,3.68),gridspec_kw={'height_ratios':[1.14,1]})
    fig.subplots_adjust(left=.082,bottom=.133,right=.98,top=.92,wspace=.20,hspace=.235)
    for j,n in enumerate([3,4,5]):
        d=np.sort(obs[(obs['n']==n)&(obs['h']*n*n<=1.72)],order='h')
        x=d['h']*n*n
        ax,bx=axs[:,j]
        for a in [ax,bx]:
            a.set_xlim(0,1.65)
            a.set_xticks([0,.5,1,1.5],['0','0.5','1.0','1.5'])
        ax.tick_params(labelbottom=False)
        ax.set_ylim(0,3.46)
        ax.set_yticks([0,1,2,3])
        letter(ax,'abc'[j]);letter(bx,'def'[j])
        ax.text(.50,1.043,f'{n} × {n}',ha='center',va='bottom',transform=ax.transAxes)
        bx.set_yscale('log')
        bx.set_ylim(6e-4,1.65)
        bx.set_yticks([.001,.01,.1,1],['0.001','0.01','0.1','1'])
        bx.minorticks_off()
        bx.set_xlabel(r'Field × area, $hn^2$')
        if j==0:
            ax.set_ylabel(r'Transfer energy, $E_j$')
            bx.set_ylabel('Weight of lower level')
        else:
            for a in [ax,bx]:a.tick_params(labelleft=False)
        for key,ow,col in [('E2','f2',gold),('E1','f1',teal)]:
            ax.plot(x,d[key],lw=.68,c=col)
            mask=np.abs(d['h']*500-np.rint(d['h']*500))<1e-8
            ax.scatter(x[mask],d[key][mask],s=9*d[ow][mask],linewidths=0,c=col,zorder=4,clip_on=True)
        ax.text(.25,2.31,r'$E_2$',color=gold)
        ax.text(.64,.65,r'$E_1$',color=teal)
        lower=1/(1+np.exp(-n*d['gap']))
        spin=d['f1']/(d['f1']+d['f2'])
        bx.plot(x,lower,color=ink,lw=1.04,ls=(0,(3,1.55)),zorder=4)
        bx.plot(x,spin,color=teal,lw=1.2,zorder=3)
        if j==2:
            i=np.argmin(spin)
            bx.plot(x[i],spin[i],marker='o',ms=3.2,mec=teal,mfc='white',mew=.7,zorder=5)
            bx.annotate(f'{100*spin[i]:.2f}%',(x[i],spin[i]),(.42,.0076),
                        arrowprops=dict(arrowstyle='-',color=ink,lw=.45,shrinkA=1,shrinkB=2.5))
        if j==0:
            bx.plot([.24,.47],[.016,.016],c=ink,lw=1.04,ls=(0,(3,1.55)))
            bx.text(.55,.016,'Trace',va='center')
            bx.plot([.24,.47],[.0037,.0037],c=teal,lw=1.2)
            bx.text(.55,.0037,'Spin',va='center',color=teal)
    finish(fig,'modes','Different weights for the same two transfer levels')
modes()


def tests():
    s=np.genfromtxt(here/'sectors.csv',names=True,delimiter=',')
    a,b=np.unique(s['K'])
    fig,(ax,bx)=plt.subplots(1,2,figsize=(6.38,2.32))
    fig.subplots_adjust(left=.078,bottom=.223,right=.973,top=.9,wspace=.32)
    letter(ax,'a',-.165);letter(bx,'b',-.18)
    for c in ax,bx:
        c.set_xscale('log')
        c.set_xlim(.0035,.9)
        c.set_xticks([.005,.02,.1,.5],['0.005','0.02','0.1','0.5'])
        c.set_xlabel(r'Magnetic field, $h$')
        c.minorticks_off()
    d=s[s['K']==b]
    ax.set_ylim(.40,1.032)
    ax.set_ylabel('Leading fraction at zero momentum')
    ax.set_yticks([.4,.6,.8,1],['0.4','0.6','0.8','1'])
    ax.fill_between(d['h'],d['frac_lo00'],d['frac_hi00'],color='#CDDFEF',lw=0)
    for x in ['frac_lo00','frac_hi00']:ax.plot(d['h'],d[x],lw=.65,c=teal)
    ax.plot(d['h'],d['frac00'],c=ink,lw=.75,marker='o',mec=white,mew=.33,ms=3.05)
    ax.text(.0048,.917,'Direct spectrum',color=ink)
    ax.annotate('Moment bounds',(.049,.922),(.0048,.754),
                arrowprops=dict(arrowstyle='-',color=teal,lw=.43,shrinkA=3,shrinkB=0),color=teal)
    for k,col,mark in [(a,gold,'s'),(b,teal,'o')]:
        g=s[s['K']==k]
        bx.semilogy(g['h'],g['pressure_width'],color=col,lw=1.05,ms=3,mec=col,
                    marker=mark,mfc='white',mew=.72,markevery=2,label=r'$K=%.4f$'%k)
    bx.set_ylabel('Band estimate interval width')
    bx.set_yticks(10.**np.arange(-10,0,2))
    bx.set_ylim(8e-11,.14)
    bx.legend(loc='lower left',frameon=False,fontsize=7,handlelength=1.7,borderpad=.16,labelspacing=.45)
    finish(fig,'benchmark','Pressure reconstruction and the information in three traces')
tests()

def delay():
    data=np.genfromtxt(here/'layers'/'diagnostics.csv',delimiter=',',names=True)
    d=data[data['n']==5]
    gap=d['gap'][np.abs(d['h']-.042)<1e-8].item()
    fig,(ax,bx)=plt.subplots(1,2,figsize=(6.38,2.43))
    fig.subplots_adjust(left=.077,bottom=.216,right=.975,top=.9,wspace=.31)
    letter(ax,'a',-.163);letter(bx,'b',-.17)
    ax.plot(d['h'],d['E2'],c=gold,lw=1.12)
    ax.plot(d['h'],d['E1'],c=teal,lw=1.12)
    ax.set_xlim(.0395,.047)
    ax.set_xticks([.04,.042,.044,.046],['0.040','0.042','0.044','0.046'])
    ax.set_ylim(1.714,2.02)
    ax.set_yticks([1.75,1.8,1.85,1.9,1.95,2.0])
    ax.axvline(.042,zorder=0,color=gray,lw=.6,ls=(0,(2,2)))
    i=np.argmin(d['gap'])
    h=d['h'][i]
    ax.plot([h,h],[d['E1'][i],d['E2'][i]],color=ink,lw=.7,marker='_',ms=3,mew=.65)
    ax.annotate(r'$\Delta E=0.03095$',(h,(d['E1'][i]+d['E2'][i])/2),(.0436,1.784),
        arrowprops=dict(arrowstyle='-',color=ink,lw=.49,shrinkA=2,shrinkB=2))
    ax.set_xlabel(r'Magnetic field, $h$')
    ax.set_ylabel(r'Transfer energy, $E_j$')
    ax.text(.0401,1.889,r'$E_2$',color=gold)
    ax.text(.0401,1.787,r'$E_1$',color=teal)
    ds=np.genfromtxt(here/'layers'/'separation.csv',delimiter=',',names=True)
    r=ds['r']
    bx.set_ylabel('Lower-level contribution (%)')
    bx.set_xlabel(r'Layer separation, $t$')
    bx.set_ylim(0,100);bx.set_xlim(0,50)
    bx.axhline(50,c=gray,lw=.61,ls=(0,(2,2)))
    bx.plot(r,100/(1+np.exp(-gap*r)),c=ink,lw=1.07,ls=(0,(3,1.5)))
    bx.plot(r,100*ds['share'],c=teal,lw=1.05)
    bx.plot([5,43],100*ds['share'][[5,43]],marker='o',ms=3.8,mfc=white,mec=teal,mew=.75,ls='none')
    bx.text(8,81,'Two-level trace',ha='left')
    bx.text(24,15,'Spin',color=teal,ha='left')
    bx.annotate(r'$t=43$',(43,100*ds['share'][43]),(33,61),arrowprops=dict(arrowstyle='-',lw=.5,color=ink))
    bx.annotate(r'$t=5$',(5,100*ds['share'][5]),(4,27),arrowprops=dict(arrowstyle='-',lw=.5,color=ink))
    finish(fig,'delay','Spin visibility through the narrow spectral gap')
delay()


def effective_counts():
    """One representative per square-symmetry orbit, ordered by radial momentum."""
    obs=np.genfromtxt(here/'tests'/'counts.csv',names=True,delimiter=',')
    fig,axs=plt.subplots(1,3,figsize=(6.38,1.86),sharey=True)
    fig.subplots_adjust(left=.09,right=.98,bottom=.24,top=.826,wspace=.174)
    for j,((K,h),ax) in enumerate(zip([(0.15,0.4),(0.18,0.3),(0.26,0.3)],axs)):
        ax.set_yscale('log')
        ax.set_ylim(.00033,.036)
        ax.set_xlim(-.07,1.54)
        ax.set_xticks([0,.5,1,1.5],['0','0.5','1','1.5'])
        ax.set_yticks([.0005,.001,.002,.005,.01,.02],['0.0005','0.001','0.002','0.005','0.01','0.02'])
        ax.minorticks_off()
        ax.tick_params(labelsize=7.1)
        ax.grid(axis='y',color='#d6dbdf',lw=.36,zorder=0)
        letter(ax,'abc'[j],off=-.115)
        ax.set_title(r'$K={:.2f},\quad h={:.1f}$'.format(K,h),fontsize=8,pad=5.8)
        for n,col,marker in [(3,gold,'s'),(4,teal,'o')]:
            r=obs[(obs['K']==K)&(obs['h']==h)&(obs['n']==n)&(obs['a']<=obs['b'])&(obs['b']<=n//2)]
            x=np.hypot(r['a'],r['b'])*2/n
            lo,hi=r['count_lower']-1,r['count_upper']-1
            y=(lo+hi)/2
            i=x.argsort()
            ax.plot(x[i],y[i],lw=.86,color=col,marker=marker,ms=4.1,mec='white',mew=.45,zorder=3)
            ax.vlines(x,lo,hi,color=col,lw=.8,zorder=4)
        if not j:
            ax.set_ylabel(r'Excess count, $N_q-1$',fontsize=8.1)
            ax.text(1.05,.0074,'3 × 3',color=gold,fontsize=7.9,va='center')
            ax.text(.94,.00067,'4 × 4',color=teal,fontsize=7.9,va='center')
    fig.text(.532,.044,r'Momentum magnitude, $|q|/\pi$',fontsize=8.1,ha='center')
    finish(fig,'counts','Sector counts from integer enclosures of shifted traces')
effective_counts()

