# /// script
# dependencies = ["matplotlib>=3.9","numpy>=2.0","reportlab>=4"]
# ///
"""All figures are vector drawings derived from lattice coordinates or the sector CSV."""
from pathlib import Path
from math import cos,sin,pi,atan2
import numpy as np
import matplotlib
from matplotlib import pyplot as plt, font_manager as fm
here=Path(__file__).resolve().parent
out=here/'figures'
out.mkdir(exist_ok=True)
# Arial is used at print scale where installed. Liberation Sans is a metric-compatible fallback.
font='DejaVu Sans'
installed=[f.name for f in fm.fontManager.ttflist]
for candidate in ['Arial','Liberation Sans']:
    if candidate in installed:font=candidate;break
ink='#1D3345'; teal='#006860'; gold='#B34421'; azure='#B34421'; plum='#22252B'
gray='#4B5057'; light='#D9DDE0'; grid='#CBD0D3'; dark='#282B30'
white='#FFFFFF'; ochre='#A23613'
plt.rcParams.update({'font.family':font,'font.size':7.7,'mathtext.fontset':'custom',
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
    ax.set_ylim(1.70,2.10)
    ax.set_yticks([1.75,1.8,1.85,1.9,1.95,2.0,2.05,2.10])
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
        ax.tick_params(labelsize=7.5)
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


def pair():
    """Two defects can move apart. The residual spin weight is small and nonzero."""
    d=np.genfromtxt(here/'pair_check.csv',delimiter=',',names=True)
    fig,(ax,bx,cx)=plt.subplots(1,3,figsize=(6.38,2.16),gridspec_kw={'width_ratios':[1,1.1,1]})
    fig.subplots_adjust(left=.032,right=.978,wspace=.46,top=.828,bottom=.22)
    for a,off,l,t in zip((ax,bx,cx),[-.085,-.26,-.21],'abc',
                         ['Relative displacement','Spin weight','Residual / leading term']):
        letter(a,l,off)
        a.set_title(t,fontsize=7.95,pad=5.5)
    ax.set_aspect('equal')
    ax.axis('off')
    ax.set_xlim(-3.46,3.46);ax.set_ylim(-3.46,3.46)
    for u in range(-3,4):
        for v in range(-3,4):
            if abs(u)+abs(v)<2:
                ax.plot(u,v,marker='x',color='#8B9399',ms=3.9,mew=.78)
                continue
            for a,b in [(1,0),(0,1)]:
                if u+a<=3 and v+b<=3 and abs(u+a)+abs(v+b)>=2:
                    ax.plot([u,u+a],[v,v+b],c='#a6b3bc',lw=.59,zorder=1)
            if abs(u)+abs(v)==2:
                ax.plot(u,v,'o',c=teal if not u*v else gold,ms=10.8,zorder=2)
                ax.text(u,v,'2' if u*v else '1',color=white,fontsize=7.25,ha='center',va='center',zorder=4)
            else:
                ax.plot(u,v,'o',color=ink,ms=2.35,mew=0)
    ax.text(.5,-.182,r'Common neighbours, $c(r)$',transform=ax.transAxes,ha='center')
    rows=d[(d['f']==1)&(d['h']<=3.05)]
    x=rows['h']
    for key,marker,col,leading in [('weight','o',teal,16*rows['z']**3),('residual','s',gold,200*rows['z']**5)]:
        bx.plot(x,leading,color=col,lw=1.04)
        bx.plot(x[::4],rows[key][::4],marker=marker,mec=col,mew=.82,mfc=white,ms=3.45,ls='none')
    bx.set_yscale('log')
    bx.set_ylim(1e-17,4e-3)
    bx.set_yticks([10.**(-p) for p in [4,8,12,16]])
    bx.set_xlim(.54,3.11)
    bx.set_xticks([1,2,3])
    bx.set_xlabel(r'Magnetic field, $h$')
    bx.text(2.05,.000013,'Pair',color=teal)
    bx.text(.7,1.65e-13,'Residual',color=gold)
    cx.set_yscale('log')
    cx.set_ylim(.9,12)
    cx.set_yticks([1,2,4,8],['1','2','4','8'])
    cx.minorticks_off()
    cx.set_xticks([1,2,3])
    cx.set_xlim(.54,3.11)
    cx.axhline(1,ls=(0,(2,2)),lw=.58,color=gray)
    for i,col,sym in zip([1,2,3],[ink,teal,gold],['o','s','^']):
        r=d[(d['f']==i)&(d['h']<=3.05)]
        cx.plot(r['h'],r['residualratio'],c=col,lw=.89,marker=sym,mfc=white,mec=col,mew=.66,ms=3.25,
                markevery=(0,8),label=r'$f=%d$'%i)
    cx.set_xlabel(r'Magnetic field, $h$')
    cx.legend(frameon=False,loc='upper right',borderaxespad=.1,handlelength=1.5,handletextpad=.45,labelspacing=.26)
    finish(fig,'pair','Relative motion of separated pairs and the residual spin weight')
pair()

