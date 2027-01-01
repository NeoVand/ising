# /// script
# dependencies = ["reportlab>=4"]
# ///
"""Build the proof note from the Markdown derivations and a vector overview."""
from pathlib import Path
from subprocess import run,check_output
from reportlab.pdfgen.canvas import Canvas
from reportlab.lib.colors import HexColor
import os
here=Path(__file__).resolve().parent
root=here.parents[2]
os.chdir(here)
out=root/'tmp/push/paper'
out.mkdir(parents=True,exist_ok=True)
title='Odd winding detects the disordered phase'
c=Canvas(str(out/'front.pdf'),pagesize=(612,792))
c.setTitle(title)
ink='#12384c'
green='#006c64'
light='#e6f2ef'
color=lambda x:c.setFillColor(HexColor(x))
def txt(x,y,s,f='Helvetica',size=11,col=ink):
    color(col)
    c.setFont(f,size)
    c.drawString(x,y,s)
def line(y):
    c.setStrokeColor(HexColor('#a5b9bd'))
    c.setLineWidth(.45)
    c.line(53,y,559,y)
def para(y,lines):
    for i,s in enumerate(lines):txt(54,y-16*i,s,'Times-Roman',12)
txt(54,739,'THREE-DIMENSIONAL ISING MODEL    /    RESEARCH NOTE','Helvetica-Bold',9,green)
line(728)
txt(53,683,'Odd winding detects the','Times-Bold',32)
txt(53,648,'disordered phase','Times-Bold',32)
txt(54,616,'A finite test, a pressure estimate and a lower bound at criticality','Helvetica',14,green)
para(581,[
'Consider the nearest-neighbor Ising ferromagnet on a periodic cube at zero field. In its',
'high-temperature graph expansion, measure how often an odd number of edges crosses',
'a chosen seam. A small probability at one size forces a much smaller one at twice that size.'])
color(light)
c.roundRect(52,414,508,108,7,fill=1,stroke=0)
for i,(metric,name) in enumerate([('10%','Pass threshold'),('9.5 q²','Next-size bound'),('48 q² / V','Mean of logs bound')]):
    x=70+163*i
    txt(x,469,metric,'Helvetica-Bold',25,green)
    txt(x,443,name,'Helvetica',10,ink)
txt(54,381,'What one box can tell us','Times-Bold',17)
para(357,[
'Write q for the odd probability and V for the number of spins. If q is at most 10%, the',
'model is above its critical temperature. Conversely every fixed coupling in that phase',
'passes at a sufficiently large size. Failure at one size is inconclusive. The pressure estimate',
'uses eight boundary conditions. A second estimator on page 8 gives a tighter bound',
'of 10 q² / V by averaging before taking the logarithm and shifting the result.'])
txt(54,260,'What follows at the transition','Times-Bold',17)
para(236,[
'At and below the critical temperature, every rectangular torus has a direction that fails',
'the test. The proposed consequence is a lower bound of log(50/41) on the excess of',
'the ordinary periodic log partition function over its extensive bulk term. No hypothesis',
'about a continuum scaling limit enters the argument.'])
line(154)
txt(54,131,'STATUS    /    PROOF PROPOSAL FOR INDEPENDENT REVIEW','Helvetica-Bold',9,green)
para(106,[
'AI-assisted derivation and exact finite checks. Lean covers the scalar contraction given the update inequalities.',
'The finite box still grows when higher precision is requested. Priority remains to be assessed.'])
c.showPage()
c.save()


def sl(t,a,b=None):
    return t[t.index(a):t.index(b) if b else None]
a=Path('README.md').read_text();b=Path('tenth.md').read_text()
man=r"""# Model and results

Take spins \(\sigma_x\in\{-1,1\}\) on a rectangular three-dimensional torus with side lengths at least three, volume \(V\), and no field. Put one bond along each positive coordinate edge. Give configuration \(\sigma\) weight
\[
 \exp\bigg(K\sum_{e=xy}\epsilon_e\sigma_x\sigma_y\bigg).
\]
Here \(K>0\) and \(\epsilon_e=-1\) exactly on the wraparound bonds selected by three boundary bits \(\tau\). The finite pressure calculation also allows nonnegative couplings depending on the coordinate direction. For the phase and mass results we use the isotropic model.

"""+sl(a,"Let \\(Z_\\tau","**Finite test.**")+r"""
Explicitly, expanding each Boltzmann factor as \(\cosh K(1+\epsilon_e\sigma_x\sigma_y\tanh K)\) selects edge subsets of even degree at every site. The unsigned probability of a subset is proportional to \((\tanh K)^{\#\text{edges}}\). Writing \(w\) for its vector of crossing parities gives \(Z_\tau/Z=\mathbb E(-1)^{w\cdot\tau}\). Thus a single untwisted simulation can supply the ratios, but computing \(A\) requires an absolute normalization as well.

**Proposed theorem.** """+sl(b,'On a zero-field','## The transverse update')+r"""
The sum over eight spin structures and projection onto even transfer states have precedents in the exact finite spin-gauge duality of [Caselle, Hasenbusch, Provero and Zarembo, Eqs. (4.49)–(4.53)](https://arxiv.org/pdf/hep-th/0103130#page=17). The quantity used here averages log partition functions. The question is how much this average differs from the bulk pressure, and whether one box can certify the answer.

"""+sl(a,'## A finite comparison','For the measured probabilities')+sl(b,'## The transverse update')


man=man.replace("## ","# ").replace("from [the independent audit](../18/README.md) ","")
man=man.replace("the eight log pressures per spin","the eight pressures per spin")
man=man.replace(r"Since \(p\ge r_i\), the axial",r"The odd trace at length \(2L\) satisfies \(O'\le O^2\) for the untwisted transverse section. Dividing by \(Z_H^0\) bounds the new axial probability. Since \(p\ge r_i\), the axial")
man+="\n"+Path("critical.md").read_text()+"\n"
man+=r"""
# Finite tests and limitations

On a side-three cube take aligned and opposed weights \(a,b\), so \(K=\tfrac12\log(a/b)\). All twisted sums are integers before removing the common edge factor \(\sqrt{ab}\). The transfer calculation groups starting layers by translations with gauge flips at negative seams. It checks all eight boundary conditions and a doubling of one coordinate. Every threshold decision below is by integer comparison.

\[
\begin{array}{r r r l}
a&b&q\ \text{(rounded)} &\text{Test}\\
\hline
11&9&0.0104833&\text{Pass}\\
4&3&0.0376069&\text{Pass}\\
7&5&0.0702996&\text{Pass}\\
10&7&0.0898261&\text{Pass}\\
13&9&0.1023085&\text{Inconclusive}\\
3&2&0.1553210&\text{Inconclusive}
\end{array}
\]
"""

man+=r"""
For \(a/b=11/9\) the ordinary pressure is \(0.70970271720\) and the eight-sector estimate is \(0.70854585558\). The latter differs by less than \(9.30\cdot10^{-7}\) from every pressure in the interval \([0.708546782548,0.708546785110]\) obtained independently by moment quadrature and convexity. That interval is conditional on the [34 integer rows of Li, Li, Qi and Sun](https://arxiv.org/abs/2612.31314). In this case the bound \(48q^2/V\) is about \(1.95\cdot10^{-4}\). The analytic guarantee is deliberately conservative.

The accompanying programs reproduce the rational comparisons, exact trace checks and independent pressure interval. The finite calculations check examples. Establishing the theorem still requires the general argument. The certificate gives no finite closed form, no unique critical amplitude and no extension to a nonzero magnetic field.
"""
man=man.replace(sl(man,'On a zero-field periodic rectangular box','the proposed results are'),r"""Writing \(q'\) for the maximum after doubling all three sides, """)
man=man.replace('a periodic rectangular nearest-neighbor ferromagnet, side lengths at least three, with the signs of the bonds crossing a coordinate seam reversed for every bit in \\(\\tau\\in\\{0,1\\}^3\\). Couplings may depend on direction but are translation invariant.', 'the box with boundary bits \\(\\tau\\).')
man=man.replace("The accompanying programs reproduce", "The Lean file ThresholdTest.lean checks the scalar contraction given the three updates. The physical inequalities and their thermodynamic consequences are outside that formalization. The accompanying programs reproduce")
from plot import plot
plot(out)
man=man.replace('# Finite tests and limitations',r"""\newpage

# Finite tests and limitations""")
man=man.replace('For \\(a/b=11/9', r"""\begin{center}\includegraphics[width=.97\linewidth]{errors.pdf}\end{center}

The plot compares the maximum absolute errors allowed by the independent reference intervals with the general bound on the eight-sector estimate. The horizontal axis is logarithmic. The reference uncertainty is included in both sets of error values.

For \(a/b=11/9""")
man+="\n\\newpage\n\n"+Path('projection.md').read_text()+"\n"
tex=check_output(['pandoc','-f','markdown+tex_math_single_backslash','-t','latex'],input=man,text=True)
pre=(here.parents[1]/'closure/closure.tex').read_text().split(r'\begin{document}')[0].replace('All link orders','Odd winding').replace('Analytic continuation and pressure bounds','A finite test for the disordered phase').replace('Summing the remaining Ising diagrams',title)
tex=pre+r'\begin{document}\setcounter{page}{2}'+'\n'+tex+'\n'+r'\end{document}'+'\n'
(out/'body.tex').write_text(tex)
run(['latexmk','-pdf','-halt-on-error','-interaction=nonstopmode','body.tex'],check=True,cwd=out)
pdf=root/'output/pdf/ising-winding-test.pdf'
pdf.parent.mkdir(parents=True,exist_ok=True)
run(['pdfunite','front.pdf','body.pdf',str(pdf)],cwd=out,check=True)

