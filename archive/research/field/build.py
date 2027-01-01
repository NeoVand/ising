# /// script
# dependencies = ["reportlab>=4"]
# ///
"""Regenerate review PDF. Requires Pandoc and a TeX distribution with latexmk."""
from pathlib import Path
from subprocess import run,check_output
from reportlab.pdfgen.canvas import Canvas
from reportlab.lib.colors import HexColor
import re,shutil,os
here=Path(__file__).resolve().parent
root=here.parents[1]
os.chdir(here)
out=root/'tmp/field/paper'
out.mkdir(parents=True,exist_ok=True)
c=Canvas(str(out/'route.pdf'),pagesize=(480,104))
ink,teal,slate,rust,sky=map(HexColor,('#123C58','#007665','#4D6170','#AE552C','#B7CED5'))
c.setTitle('One cut and one periodic component')
def line(points,color=teal,w=1.7):
    c.setLineWidth(w)
    c.setStrokeColor(color)
    for (x,y),(u,v) in zip(points,points[1:]):c.line(x,y,u,v)
def dot(x,y,k=teal,r=2):
    c.setFillColor(k);c.circle(x,y,r,fill=1,stroke=0)
def label(x,y,s,b=False):
    c.setFillColor(ink if b else slate)
    c.setFont('Helvetica-Bold' if b else 'Helvetica',10 if b else 9)
    c.drawCentredString(x,y,s)
line([(0,103),(480,103)],sky,.6)
line([(0,1),(480,1)],sky,.6)
for k,(a,b) in enumerate([('Open connection','Two fixed endpoints'),('Periodic connection','One free component'),('Choice of starting point','Divide by the number of starts')]):
    x=80+160*k
    label(x,84,a,True);label(x,11,b)
    pts=[(x+i*11-55,49+j*10) for i,j in [(0,0),(1,0),(1,1),(2,1),(3,1),(3,0),(4,0),(5,0),(5,-1),(6,-1),(7,-1),(7,0),(8,0),(9,0),(10,0)]]
    line(pts)
    for u,v in pts:dot(u,v,teal,1.55)
    if k:
        c.setDash(2,2)
        for u in [x-55,x+55]:line([(u,28),(u,72)],slate,.8)
        c.setDash()
        line([(x-55,69),(x+55,69)],slate,.6)
        for d in [-1,1]:
            u=x+55*d
            line([(u-d*4,72),(u,69),(u-d*4,66)],slate,.6)
    if k==2:
        for i in [0,2,4,6,8]:dot(x+11*i-55,49+10*({2:1,6:-1}.get(i,0)),rust,3.2)
    else:
        for i in [-1,1]:dot(x+55*i,49,rust,3.2)
c.save()

def clip(t,start,end=None):
    t=t[t.index(start):]
    return t[:t.index(end)] if end else t
def read(name):return Path(name).read_text()
w=read('weights/README.md')
g=read('geometry/README.md')
r=read('referee.md')
geo=clip(g,'## 1. Ingredients','## Finite combinatorial check')
geo=re.sub(r'## (\d+)\. ',r'## G\1. ',geo).replace('§3','§G3').replace('§4','§G4')
geo=geo.replace('of the companion note','of §3').replace('by switching','by the splitting argument')
geo=geo.replace('in §3','in §G3')
geo=geo.replace('by the companion','by the preceding')
geo=geo.replace('the proposition','the geometric estimate')
geo=r"""**Proof of (8).** We prove a slightly stronger assertion. With radius \(n/16\) the exceptional expected count is still exponentially smaller. Write \(a\le1\) for the axial cone density supplied by §4, and take \(s=a/16\) below. Constants in this argument are chosen before taking the large-volume limit. The symbol \(J\) in §§G1–G5 denotes a slab count, distinct from the curvature matrix on page 1.

"""+geo
main='# Finite-volume normalization\n\n'+clip(w,'Consider the isotropic','## 10.')
main=main.replace('## ','# ').replace('Cut a regular ring',geo+'\n\n## Closing the ring\n\nCut a regular ring')
main=main.replace('the geometry note','the proof below').replace('geometric argument','geometric estimate')
main=main.replace('the polynomial-times-exponential first bound in the geometric estimate', r'\(\mathbb E\mathcal N\le Cn^C e^{-mn}\) after summing the records')
main=main.replace('The rest of this note assumes (8).','We prove (8) next.')
main=main.replace('conditional on the geometric estimate (8)','using the geometric estimate (8)')
main=main.replace('under (8) and the stated published inputs','using (8) and the stated published inputs')
main=main.replace('For near-axial',clip(r,'For a fixed finite vertex set','## A.')+'For near-axial')
main=main.replace('The lower bound is inclusion.',r'This comparison is for \(k\ge1\), with \(w^\theta_0=1\) a formal empty term. The lower bound is inclusion.')
main=main.replace('Counting each unrooted realization',r'Double-mark the physical ring at a letter start and a free cut with weight \(1/(Mb)\), and forget either mark. Counting each unrooted realization')
main=main.replace('The later rounds contribute',r'The elementary tiling argument at the end of Appendix D justifies this limit. The later rounds contribute')
main=main.replace('This is the flux identity of the [cyclic outline](../../../Opus/round4/tex/cyclic_renewal.tex).','')
main=main.replace(clip(main,'The [companion derivation]','We prove (8)'), '')
main=main.replace('The [geometric estimate](../geometry/README.md) is required here in the following precise form:', 'We need the following bound.')
main=main.replace('Here we need no monotonicity of truncated correlations in ordinary couplings.',r'''The distinction between the two kinds of comparison is essential. The following three-spin test is due to the Antigravity audit. On the path \(1\!-\!0\!-\!2\) with \(e^K=e^h=2\), direct summation gives \(\operatorname{Cov}(\sigma_0,\sigma_1)=1632/18605\). Removing edge \(02\) increases it to \(60/361\). We compare deletion ratios under bond removal and reserve the sharp decay estimate for the full bulk.''')
alt=r"""
\newpage

# Appendix. A second proof of the bulk estimates

The proof above relies on the published cone and regularity estimates. Here we give a separate proposal for deriving the needed local statements. It is enough to find many narrow layers and then force single-site passages on some of them. No strict angular bound is used until the open renewal law has been built. This appendix can be reviewed independently of the torus surgery.

"""+clip(r,'## A.','The decisive estimates')
end=r"""
\newpage

"""+read('parity/README.md')+r"""
# Verification and provenance

"""+clip(w,'Run [check.py]','The construction adapts').replace('Run [check.py](check.py)','Run weights/check.py')+clip(g,'Run '+chr(96)+'python3').replace(chr(96)+'python3 research/field/geometry/check_cut.py'+chr(96),r'geometry/check\_cut.py')+r"""

**Pressure and local spin estimates.** The Lean calculation in FluxTower controls all later cube doublings given the three finite deficit estimates and the bulk limit proved in TransferLimit. FieldEstimator connects that result to periodic Ising transfer sums. The leading term, rescaled by the three cross-sectional areas, is still an analytic input. FieldBand proves (17) and the resulting bound on the number of leading modes for a nonnegative spectrum given the two sector trace estimates. FieldRecovery derives the pressure estimate given those estimates, a trace identity and the three cover estimates. The auxiliary bound on the squared trace follows from the first moment and the unshifted cover estimate. The geometric, analytic and shifted-trace inputs have no Lean certification.

The hard-pin and covariance comparison proofs in PinPhysical apply in the explicit contraction regimes of the earlier work. In these regimes the companion Lean results prove the logarithmic pressure rate for every finite-index period lattice. For the even-sum sublattice they identify \(\xi((1,1,0))\) as the rate. They leave the strict diagonal inequalities and the cancellation in Theorem 2 of the earlier manuscript open. The full Theorem 5 also remains open in Lean.

**Sources.** The main bulk reference is S. Ott, [Sharp asymptotics for the truncated two-point function of the Ising model with a positive field](https://arxiv.org/abs/1810.06869), especially Theorems 1.2, 1.3 and 6.1. The companion files include the Opus zero-field proof and cyclic outline (round 4), the subsequent Opus field draft (round 5) and our earlier positive-field notes. They are working documents. The Opus and present field arguments use different normalizations for isolated vertices. In the present convention the deletion ratio includes the field factor. With unit isolated-vertex partition function the ratio is multiplied by \((\cosh h)^{|D|}\), and the internal weight by its inverse square. This leaves every marked weight unchanged.

The proposed advance is a route from a bulk decay law to an absolutely normalized finite-volume correction. Novelty, all constants in the limiting arguments and the independent appendix remain subject to external review.
"""
spec=read('spectrum.md')
spec=spec[:spec.index('To verify the error,')]+r'''This is the comparison of (S1) with (S5), with \(t\) in place of the longitudinal length and the same section at both lengths. The proof uses absolute errors uniform over the entire translation group.

'''+spec[spec.index('**Two nonnegative moments.'):]
spec=spec.replace('Finite Fourier inversion of (16)','Substitution of (16) into the shifted trace and finite Fourier inversion')
main=main[:main.index('**Scope.**')]+r'''This part proves the proposed unshifted formula. Its pressure correction uses the aggregate trace. We next separate the momenta.

'''
spectrum=read('shear.md')+'\n\n'+spec+'\n\n'+clip(read('shiftreview.md'),'## Corollary.').replace('## Corollary.','# 12.')
end=end.replace('**Pressure and local spin estimates.**',r'''**Shifted test.** In addition, the test directory checks 48 shifted covers exactly on square and rectangular sections. Diagonalizing the translation blocks at 60 decimal digits reproduces 72 sector traces with maximum relative residual below \(8\,10^{-60}\). If one forgets to double the shift, six checks on the rectangular section fail. A three-by-three section alone misses this error since \(2w=-w\) there and opposite shifts give the same trace.

The two-moment inequality also yields a finite diagnostic independent of an asymptotic ansatz. With \(S,T',a\) as in (17), \(a^2\le T'\le aS\) gives, for \(S>0\),
\[
 S-\sqrt{T'}\le S-a\le S-T'/S\le2(S-\sqrt{T'}).
\]
Thus two measured sector traces bound the omitted mass even when the asymptotic gap is unknown.

**Pressure and local spin estimates.**''')
man=main+spectrum+alt+end
man=man.replace('This is how to use (R1)', 'We can now use (R1)')
man=man.replace('in the geometry note', 'in §§G1–G5')
man=man.replace('the geometry note', '§§G1–G5')
man=man.replace('of the weight calculation','above')
man=man.replace('in the weight calculation','above')
man=man.replace('the companion note','the preceding argument')
man=man.replace('in the companion','in the preceding')
man=man.replace('See the interface check for the direction of the resulting inequality.', '')
man=man.replace('I claim that','We claim that')

man=re.sub(r'\[([^\]]+)\]\((?!https?://)[^)]+\)',r'\1',man)
man=man.replace('of the companion note','of §3')
man=man.replace('the companion calculation, §§1–3','§§1–3').replace('in the weight calculation','above')
man=man.replace('1-p=2l','1-p_H=2l')
man=man.replace(' p=\\frac{1+U',' p_H=\\frac{1+U').replace('1-p\\)','1-p_H\\)').replace('1-p=2U','1-p_H=2U').replace('(1-p)', '(1-p_H)').replace('log p/', 'log p_H/')
tex=check_output(['pandoc','-f','markdown+tex_math_single_backslash','-t','latex','--wrap=none'],input=man,text=True)
pre=read('../closure/closure.tex').split(r'\begin{document}')[0].replace('All link orders','Nonzero magnetic field').replace('Analytic continuation and pressure bounds','Winding and the pressure correction').replace('Summing the remaining Ising diagrams','The pressure cost of winding at nonzero field')
pre+=r"""
\usepackage{titlesec}
\titleformat{\section}{\color{ink}\Large\bfseries}{}{0pt}{}
\titleformat{\subsection}{\color{teal}\large\bfseries}{}{0pt}{}
\titlespacing*{\section}{0pt}{12pt}{4pt}
\titlespacing*{\subsection}{0pt}{10pt}{3pt}
\raggedbottom
\widowpenalty=8000
\clubpenalty=8000
"""
tex=pre+r'\begin{document}'+'\n'+read('front.tex')+'\n'+tex+'\n'+r'\end{document}'+'\n'
(out/'proof.tex').write_text(tex)
run(['latexmk','-pdf','-halt-on-error','-interaction=nonstopmode','proof.tex'],check=True,cwd=out)
dest=root/'output/pdf/ising-field-winding.pdf'
dest.parent.mkdir(parents=True,exist_ok=True)
shutil.copyfile(out/'proof.pdf',dest)
print(dest)
