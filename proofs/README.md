# Online Resource 2

Communications in Mathematical Physics

Finite-size pressure and the spin spectrum of the three-dimensional Ising model

Mostafa ‘Neo’ Mohsenvand, Massachusetts Institute of Technology, mmv@mit.edu

## From the Hamiltonian

Theorem 2 is the main formalized result in the current article. The Lean proof uses an alternative argument at some steps. The file paths below are relative to this archive. Most public zero-field declarations are in FieldParity.Local.Zero. The free radius R in the text corresponds to the natural-number parameter r+1 in the code.

| Article statement | Source under research/field/ | Role |
| --- | --- | --- |
| Theorem 2, cylinder comparison | zero/ZeroPressureGap.lean, zero/ZeroPressureGain.lean | Physical eigenvalue lists and the transport of every common upper bound on excited ratios. The code marks a component and takes long roots. |
| Theorem 2, bulk response | zero/ZeroHeadline.lean, renew/RenewDirectionPressure.lean | All ordered fields, nonzero displacements and integer directions. |
| Theorem 2, shell interval and pressure rate | zero/ZeroMain.lean, zero/ZeroExact.lean, closing/CloseFlatWindow.lean | Joint finite bounds and the zero-field limit, allowing zero mass. |
| Lemma 4, component size | zero/ZeroResults.lean, zero/ZeroBulk.lean | Uniform fields, weakened bonds and arbitrary sources. A passing zero-field free shell characterizes finite susceptibility. Matching the usual subcritical phase uses the published sharpness theorem. |
| Finite spectra and field estimates | fourier/ShiftPerron.lean, lee/ColorSection.lean, lee/ColorOptimalBulk.lean | Physical transfer data, Lee–Yang coefficient estimates, pressure bounds and the lower bound 2h on the gap. |
| Finite sector intervals | refinement/RefineMeasured.lean, certificate/MomentWidth.lean | Algebra of finite moments. Asymptotic error statements in this part have additional hypotheses. |

## Limits

The positive-field theorem proposed_rates in zero/ZeroFieldRates.lean assumes rect_bound. Its unconditional companion physical_floor is one-sided. The cut witness bound in renew/RenewWitness.lean handles unions once the required opening has been supplied. These statements cannot stand in for the construction of all the physical cuts, the exchange and the control of large momenta.

Theorem 1, the finite odds comparison, the written proof of Lemma 5 and Proposition 6, Theorem 3, Propositions 8–10, Corollary 11, Theorems 12–13 and the generating-function conclusions are not certified as a complete chain in this archive. The supplementary numerical computations are independent of Lean. The published spin asymptotics are an external mathematical input. The older conditional spectral development is retained for dependency integrity. Its hypotheses have not been silently identified with facts about the Hamiltonian.

## Reproduction

Use Elan, Python 3 and the pinned Mathlib project inside lean. Start from the archive root.

    shasum -a 256 -c SHA256SUMS
    (cd lean && lake exe cache get)
    python3 -u research/field/verify.py --jobs 4
    python3 -u research/field/check_closure.py

The source replay used Lean 4.35.0, the pinned library cache and a fresh project output directory. The final check imports all 652 modules together and compares 2,678 dependency reports for 2,676 names. Only propext, Classical.choice and Quot.sound are allowed. The file replay.txt is the raw parallel build transcript. A few progress lines interleave. The joint result is at its end. The per-file reports are included. The archive omits generated objects and Mathlib cache files.

