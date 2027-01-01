# Reading the preprint

[Article](../manuscript/ising.pdf) · [Source](../manuscript/main.tex) · [Proof map](../proofs/README.md) · [Numerics](../numerics/README.md)

The model is the nearest-neighbour ferromagnet on the simple cubic lattice, with positive coupling $K$ and field $h\geq0$. Pressure means the log partition function per spin. For the leading periodic coefficient, the parameters are fixed in the massive regime, either $h>0$ or $h=0$ with $K<K_c$.

## The periodic box

Start with [the definitions and Theorems 1–3](../manuscript/results.tex). A trace counts excited transfer eigenvalues with their multiplicities. A connected spin correlation weights them by squared overlaps. The question in Theorem 1 is how to recover the absolute trace from the weighted asymptotic.

1. [Section 2](../manuscript/comparison.tex) relates the two-sheet partition ratio to a free component with odd seam parity. The field comparison also gives a quantitative cost for changing the pressure.
2. [Section 3](../manuscript/opening.tex) opens a winding component and bounds its weight. When checking Lemma 5, track the recovery record, repeated crossings and the number of free transverse placements.
3. [Section 4](../manuscript/exchange.tex) compares two short rings with one ring of double length. The cut must be recoverable in both directions. Check the counting factors under repeated patterns and translations, and the separate estimate at large momentum.
4. [Section 5](../manuscript/spectrum.tex) uses the bulk spin asymptotic and a Gaussian sum over momenta. The conclusion concerns momenta of order $n^{-1/2}$. It supplies no uniform onset scale at criticality.

The [measured sector intervals](../numerics/tests/counts.csv) and [visibility experiment](../numerics/layers/README.md) illustrate why a leading spin weight alone cannot count levels.

## The formal result

For the cylinder field inequality, start with [pressure_gap_physical](../proofs/research/field/zero/ZeroPressureGap.lean). For the covariance and directional rates, see [field_response](../proofs/research/field/zero/ZeroHeadline.lean). For the common shell interval see [joint_cube](../proofs/research/field/zero/ZeroMain.lean), and for the zero-field pressure rate see [ZeroExact](../proofs/research/field/zero/ZeroExact.lean).

The formal argument has its own dependency chain. In particular, bounding a rate does not supply the leading coefficient. The [supplement guide](../proofs/README.md) identifies hypotheses still present in other declarations.

## Changing the boundary

[Section 6](../manuscript/slab.tex) considers successive thickness differences for free faces. Above the zero-field critical temperature, two crossings compete with a field-dependent single crossing. Check that the same field is used throughout each pressure tail, and distinguish the shrinking-field proof from the fixed-positive-field proof. [Section 7](../manuscript/endpoint.tex) studies the directional rate as the field grows.

## Plane measurements and pair motion

- [Section 8](../manuscript/kernel.tex) gives a scalar return expansion. The [pressure bound](../manuscript/bound.tex) uses plane sums as functions of all larger fields. A finite separation cutoff still requires infinite transverse planes.
- [Section 9](../manuscript/pairs.tex) sums all lengths at each fixed excess order. The two poles of the leading spin measure are identified in the square-invariant sector. Other states may be invisible to that spin.
- [Section 10](../manuscript/motion.tex) resolves the remaining pair motion. Key checks include the first-order hopping operator, the shrinking annulus, the logarithmic singularity and the analytic-minor argument. The last step allows an exceptional set of at most countably many positive fields at each coupling.
- [Section 10.1](../manuscript/motion.tex) reduces the limiting resolvent to elliptic integrals. The [independent calculation](../numerics/elliptic.py) propagates integer walk weights on the exterior lattice and tests the formula at 15 parameters.
- [Section 11](../manuscript/end.tex) collects limitations, verification scope and declarations. The elliptic formula is specific to the scaled pair response.
