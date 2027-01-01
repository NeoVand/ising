# Finite-size pressure and the spin spectrum of the three-dimensional Ising model

**Mostafa “Neo” Mohsenvand** · Massachusetts Institute of Technology · [mmv@mit.edu](mailto:mmv@mit.edu)

[Read the preprint](manuscript/ising.pdf) · [Browse the proofs](proofs/README.md) · [Reproduce the figures](numerics/README.md) · [Review the arguments](docs/reading-guide.md) · [Automated checks](https://github.com/NeoVand/ising/actions/workflows/checks.yml)

A periodic box counts every transfer state. A spin measurement weights each one by how strongly it couples to the spin. **How much of the box pressure can we recover from that weighted signal?**

This repository contains a research preprint, its Lean development and the calculations behind the figures. The paper is under author review. Some results have machine-checked proofs. Others are mathematical arguments presented for scrutiny. The general three-dimensional bulk pressure in closed form remains open here.

## Two ways to see the spectrum

**What does the box count?** In the massive regime the paper proposes the following leading excess of the periodic pressure per site over its bulk value.

$$
p_n-p \sim \frac{3\sqrt{\det H}}{2\pi n^2} \exp(-mn).
$$

Here $m$ is the inverse correlation length along an axis and $H$ measures its curvature in the two transverse directions. The key step compares two winding components with one of twice the length. [Theorem 1](manuscript/results.tex) states the result. [Sections 3–5](docs/reading-guide.md#the-periodic-box) give the argument.

**What can a spin measurement hide?** At high field two isolated peaks account for all but a fraction of order $z^5$ of the normalized plane-spin signal, where $z=e^{-2h-12K}$. In the proposed scaling limit, the motion of separated defects in that small remainder reduces to a Green function on a punctured square lattice.

![Relative motion of two separated defects, transfer weights on a three-by-three section, and the residual weight normalized by its leading term](docs/pair-motion.png)

*Figure 5. The left panel shows the relative positions available to a pair in the bulk. The other panels compare theory with direct diagonalization on a finite section. [Plot source](numerics/plots.py) · [Data](numerics/pair_check.csv) · [Precision check](numerics/pair_precision.py)*

## What has been verified?

| Result | Where to look | Evidence |
| --- | --- | --- |
| Field response, the common mass and gap interval, and the zero-field pressure rate | [Theorem 2](proofs/README.md) | Lean, from the Hamiltonian with the stated hypotheses |
| Leading pressure coefficient and sector count | [Opening](manuscript/opening.tex) · [Exchange](manuscript/exchange.tex) · [Spectrum](manuscript/spectrum.tex) | Written proof using published bulk asymptotics |
| Crossover for free slabs in a vanishing field | [Theorem 3](manuscript/slab.tex) | Written proof |
| Pressure estimates from plane correlations | [Recurrence](manuscript/kernel.tex) · [Uniform bound](manuscript/bound.tex) | Written proofs and 56 finite comparisons |
| Summation over return lengths at each fixed excess order | [Theorem 12](manuscript/pairs.tex) | Written proof and 174 further integer coefficient checks |
| Obstruction to linear recurrences with polynomial coefficients in separation | [Theorem 13](manuscript/motion.tex) | Written proof for each positive coupling outside at most countably many positive fields |
| Elliptic formula for limiting pair motion | [Section 10.1](manuscript/motion.tex) · [Walk calculation](numerics/elliptic.py) | Written derivation and 15 checks through walk length 132 |

The recurrence result concerns **separation between planes**. It leaves open formulas in the temperature or magnetic field. The finite examples cannot establish an infinite-volume theorem.

## Reproduce a result

With Python 3.11 or newer, run the following from a fresh checkout. The default check requires only the standard library and works offline.

~~~sh
git clone https://github.com/NeoVand/ising.git
cd ising
python3 scripts/check.py
~~~

This checks both resource manifests, reconstructs 75 sector intervals from 225 recorded traces, verifies the spin crossover at layer 43, and reruns the plane, switching and return-coefficient tests in a temporary directory.

| Command | Additional tools | Output |
| --- | --- | --- |
| `make paper` | TeX Live with latexmk, pdfLaTeX, newtx and TikZ | Typeset paper in `build/paper/main.pdf` |
| `make source` | Python | Standalone TeX source archive |
| `make figures` | [uv](https://docs.astral.sh/uv/) | Three vector plots in `build/numerics/figures/` |
| `make integer` | C++17 with 128-bit integers | Fresh contraction and exact comparison with the recorded traces |
| `make extended` | uv | Bulk series, elliptic evaluation and 55-digit diagonalization |
| `make lean JOBS=4` | [Elan](https://github.com/leanprover/elan) and disk space for Mathlib | Source replay followed by a joint axiom check |

Figures 1 and 2 are drawn directly in LaTeX. The [numerical guide](numerics/README.md) also covers the larger transfer computations. The [Lean guide](proofs/README.md) gives individual commands and the exact verification boundary.

## How to read the repository

- [manuscript/](manuscript/) contains the [PDF](manuscript/ising.pdf), [main source](manuscript/main.tex), section files and vector figures.
- [numerics/](numerics/) contains the numerical supplement with input tables, integer tests, scripts and plotted data.
- [proofs/](proofs/) contains the formal supplement. The [recorded replay](proofs/replay.txt) covers **652 Lean modules** and **2,678 dependency reports** for 2,676 distinct declarations. The permitted dependencies are propositional extensionality, classical choice and quotient soundness.
- [archive/](archive/) preserves earlier research programs, independent numerical checks and additional Lean experiments. Those experiments fall outside the main replay.
- [scripts/](scripts/) contains the repeatable checks and source export tools.

## Review and attribution

Corrections are welcome. Please identify the theorem, equation or source file, the step at issue and, where possible, a counterexample or reproducible calculation. The [reading guide](docs/reading-guide.md) points to the most delicate steps.

For citation, use the author and title above and include the commit identifier of the version consulted. A [citation file](CITATION.cff) is provided. The preprint documents the use of AI tools in mathematical development, writing, formalization, tests and figure code. This repository makes no claim of journal acceptance or independent peer review.
