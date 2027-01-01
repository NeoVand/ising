# Finite spin visibility in periodic layers

## Reproduce

Run in this directory with uv, a C++17 compiler and a Python interpreter. The Python files declare the needed packages. The C++ extension builds in a temporary directory. One CPU suffices. The complete scan reads the independently computed table ../sectors.csv.

    uv run scan.py
    uv run trivial.py test
    uv run trivial.py scan
    uv run trivial.py fine
    python3 diagnose.py

The tables are floating-point diagnostics. Eigenpair residuals test backward error, without certifying the ordering of all eigenvalues. The finite data neither validate a thermodynamic limit nor resolve a singularity as the field vanishes.

## Transfer and normalization

There are N=n² spins, with periodic boundary in both directions. Use a bit for each spin, with one denoting positive spin. Let W count unlike horizontal nearest-neighbor pairs (count each bond once), M count negative spins and X_i flip one spin. For the full physical symmetric transfer matrix T use

    D(s) = exp(−K W(s) − h M(s))
    T = exp[(3K+h)N] D [∏ᵢ (I + exp(−2K) Xᵢ)] D.

The product includes the sum over all vertical choices. This normalization follows by splitting the two intralayer weights and the field equally between adjacent transfers. The leading eigenvalue λ₀ refers to the whole layer. loglam includes its physical scalar. Energies in a given subspace are Eⱼ=−log(λⱼ/λ₀), ordered after removing the Perron vector g if present. gap=E₂−E₁ and ratio=exp(−n gap) compare the first two excited contributions to a depth-n trace. This ratio is distinct from a spin overlap.

For momentum integers qx,qy and q=2π(qx,qy)/n, use F_q(s)=Σₓσₓ exp(i q·x)/n. Put v=(F_q−⟨g,F_q g⟩)g with unit g. Then var=‖v‖², Aⱼ=|⟨ψⱼ,v⟩|², fⱼ=Aⱼ/var for unit eigenvectors ψⱼ. Degenerate eigenvalues require summing weights over their common eigenspace. For the leading two levels at q=0 in the displayed scan the computed energy differences are positive and well separated from numerical error.

## Two distinct calculations

1. The files n3.csv and n4.csv use the full momentum sector. A normalized character vector is built on each translation orbit whenever every stabilizer translation acts with phase one. A matrix product expands the vector to all 2ᴺ spin configurations, applies N two-spin-state updates by pairs that differ in one bit, then reads one component per orbit using equivariance. At zero momentum the dimensions are 64 and 4,156. Relative residuals use the lifted vectors on the whole spin space. Gram deviations and translation errors are recorded separately. The (1,0) and (0,1) sector energies must agree under axis exchange. At n=3, both leading excited energies in sectors (0,0) and (1,0) are compared with the direct calculation in ../sectors.csv for all 66 common coupling-field pairs, to absolute tolerance 10⁻¹¹.

2. The trivial_*.csv files and diagnostics.csv restrict to the invariant subspace of translations AND the point group D₄. This space contains g and v for q=0 because the transfer commutes with every symmetry, its positive leading eigenvector is unique and the total spin is invariant. Thus all modes contributing to this particular spin correlation can be taken in the reduced space. An excited eigenvalue in a different symmetry class could be larger without contributing. In particular, the n=5 result should be described as a spin-channel calculation. The reduced dimensions for n=3,4,5 are 26, 805 and 172,112, respectively. The first two energies and fractions are compared with calculation 1 for n=3,4 on the 136-point common scan at absolute tolerance 10⁻¹⁰. The third eigenvalues need not agree.

For the second calculation, retain one unit vector per orbit. The amplitude on a spin configuration is its orbit coefficient divided by the square root of its orbit size. To multiply by the vertical factor write Sⱼ for the mean of all products of j different Xᵢ, with S₀=I. Then

    A = Σᵢ Xᵢ
    A Sⱼ = (N−j) Sⱼ₊₁ + j Sⱼ₋₁
    S_{N−j} = C Sⱼ     (C=∏ᵢ Xᵢ)
    ∏ᵢ(I+x Xᵢ) = Σⱼ binom(N,j) xʲ Sⱼ.

The recurrence counts flips outside and inside a fixed j-element subset. Spin reversal C pairs complementary subsets. Thus the product needs only floor(N/2) sparse applications of A. All operations on A store N neighbor-orbit indices per representative, with repetitions. Orbit sizes are restored after multiplication. No truncated exponential or time discretization is used. The test run also checks an invariant Walsh polynomial in every degree j. Its vertical eigenvalue is (1+x)ᴺ⁻ʲ(1−x)ʲ, seen by diagonalizing the individual Xᵢ. Eigenpairs are computed with the symmetric Lanczos solver for real sectors, and the complex Hermitian solver for nontrivial characters. The residual column gives the maximum of ‖Tψ−λψ‖/λ among the four computed unit eigenvectors.

## Integer separation for resolving the lowest mode

At fixed layer size the infinite-cylinder connected spin correlation divided by its equal-plane variance equals Σⱼ fⱼ exp(−r Eⱼ). Let L(r) be the first term's share. For Δⱼ=Eⱼ−E₁ and R=1−f₁−f₂, positivity gives

    f₁ / [f₁+f₂ exp(−r Δ₂)+R exp(−r Δ₃)] ≤ L(r)
        ≤ f₁ / [f₁+f₂ exp(−r Δ₂)].

These inequalities are exact in terms of the exact spectrum. Their evaluations here use floating-point estimates. r_lo and r_hi bracket the first nonnegative integer r at which L(r) reaches one half by finding when each envelope reaches one half. share_n_lo and share_n_hi evaluate the bounds at r=n. before_* and after_* evaluate them at max(r_hi−1,0) and r_hi. This is a visibility criterion for a two-point function, independent of the finite pressure estimator.

All invariant-sector rows use K=½ log(7/4). trivial_scan.csv contains fields h=0,0.002,…,0.270 for each size. The fine scan resolves the intervals near zero and near the n=5 minimum level separation. diagnostics.csv is the sorted union without duplicates. At h=0 this K is an ordered-side finite-volume test only. Neither an asymptotic exponent nor a law for the observed narrow gaps can be inferred from three layers.

## A check by direct transfer iteration

For n=5 and h=0.042 the test mode also writes separation.csv from a fresh Lanczos run with a different start. Starting at v, apply T/λ₁ once per separation, removing numerical leakage onto the Perron vector after each multiplication. The direct ratio A₁/⟨v,(T/λ₁)ʳv⟩ is compared to both bounds at every separation from 0 through 50. This uses the entire reduced transfer matrix implicitly. It does not require fitting an exponential to correlator samples.

At this point E₁≈1.81114 and E₂≈1.86956. The leading term has about 7.44% of the equal-plane spin weight and about 10.09% of the correlation at separation 5. The first and second terms carry trace weights in the ratio 1 to 0.747 at depth 5, independent of their spin weights. The first term reaches a majority of the connected spin correlation at separation 43. The absolute correlation is already extremely small there. This example illustrates why the existence of nonzero overlap alone says little about its visibility at finite distance.
