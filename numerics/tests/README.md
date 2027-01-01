# Integer calculation of sector counts

Run python3 -B counts.py in this directory to reproduce counts.csv using only
the standard library. To repeat the raw contractions in a temporary directory,
run sh reproduce.sh with a C++17 compiler supporting unsigned 128-bit integers.
The script compares integer.csv with its reconstruction before running the sector
bounds. Each of the two endpoints in integer.csv is hex-encoded and divided by
2^103. The suffix gives the length divided by the width. All six rows of
parameter and size combinations use the same physical transfer convention.
The common scale cancels. No externally tabulated expansion coefficients enter.

## Integer contraction and error control

Write A=n². With W the number of unlike layer bonds and M the number of
minus sites, D=exp(−K W−h M). Divide the physical transfer matrix by
4 exp((3K+h) A). The remaining operator is D, followed by one two-state
matrix [[1,b],[b,1]] for each site, followed by D and division by 4,
where b=exp(−2K). The periodic n=3 and n=4 layers each count one positive
horizontal and vertical bond from every site.

All elementary weights are exp(−j/100). integerWeights.py bounds exp(j/100)
from below by its degree-100 Taylor sum, and from above by that sum plus
twice its degree-101 term. This follows from j/100 ≤ 15 and successive
ratios at most 15/102 for the remainder. Invert the rational endpoints
and round outwards in units of 2^−63. The resulting integer weights are
between 1 and 2^63 inclusive.

integer.cpp propagates each column with both rounded weight arrays.
The column starts at a coordinate unit vector, in units of 2^−100.
All factors are nonnegative, so floor multiplication on lower endpoints
and ceiling multiplication on upper endpoints give enclosures by
induction. Division by 4 rounds in the same directions. For a weight b
in integer units the quantity v b / 2^63 is evaluated by splitting v
at bit 63. Only the low product needs rounding. No unsigned overflows
occur for the following reasons.

* Each column entry starts a step at or below 2^107, checked after
  every complete step. A weight operation never increases its argument.
  Each pair addition can at most double the current maximum. There are
  at most 16 such stages, giving at most 2^123. Both parts of the
  product fit independently, including the low rounding increment.
* Sum a column over all eight point-group images of the shift and
  multiply by the orbit size. The orbit sizes sum to 2^A. Thus the
  largest aggregate is at most 2^(107+3+16)=2^126. The additional factor
  8 in the denominator explains 103 fractional bits in the raw file.

This orbit identity follows by averaging the shifted diagonal element
over the translation and point group. Translations commute with the
shift, whereas a rotation or reflection acts on the displacement.
Stabilizers have equal multiplicity on the orbit. A fixed displacement
evaluated only on the representative would give a different answer.

## Effective counts in every centered sector

counts.py reads integer.csv alone. It has no need for the high-field
coefficients or the five-by-five spectrum. counts.csv has 75 rows,
one for every sector on every tested layer, including conjugate partners.
K, h and n identify the model and layer. The indices a and b range
from 0 to n−1 and give q = 2π(a,b)/n.

* count_lower and count_upper bound N_q = S_q(n)²/S_q(2n).
* second_power_upper bounds the nth power of the ratio of the
  second-largest to the largest centered eigenvalue in the sector.
* second_ratio_upper bounds the ratio itself.
* first_share_lower bounds the largest centered nth power divided
  by the sum of all such powers in that sector.

The raw Fourier sums A_q, B_q and C_q use the scaled transfer operator
at depths n, 2n and 4n respectively. For the nth power x of its Perron
root use the larger of sqrt(C_0/B_0) and
sqrt((B_0+sqrt(2 C_0−B_0²))/2), and the upper bound C_0^(1/4).
The discriminant is checked positive on every row.
With δ equal to 1 at zero momentum and 0 elsewhere, the count is

    (A_q − δ x)² / (B_q − δ x²).

Only the zero sector needs a numerical enclosure of x. Every
denominator is checked strictly positive. An independent arrangement
of the same quantities using normalized moments is checked for overlap,
and the script tests all signed-coordinate symmetries. Fixed-point
arithmetic uses the same outward operations as the pressure calculation.
The CSV rounds lower endpoints down and upper endpoints up to multiples
of 10^−15. An integer search checks the last nth-root rounding directly.

For shares p_i in decreasing order and count N<2, the largest satisfies
p_1 ≥ 1/N > 1/2 and 1/N ≤ p_1²+(1−p_1)². Solving the quadratic gives
p_1 ≥ (1+sqrt(2/N−1))/2. Using p_2 ≤ 1−p_1 gives the stated upper bounds.
Each assertion about extrema in the manuscript is checked after decimal
rounding. These counts depend on both depth and section size. They
measure concentration, not the number of states of nonzero weight.
