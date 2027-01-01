import IsingBounds.Torus
import IsingBounds.Local

/-!
# From the finite spin Hamiltonian to the bulk pressure

A configuration is represented by its set of negative spins. The field
may have either sign. The volume limit and its series are proved directly
for the normalized logarithm of the spin partition sum.
-/
noncomputable section
open Finset Filter Topology
namespace IsingBounds.Torus

def spinAt {N : ℕ} (S : Finset (Fin N)) (v : Fin N) : ℝ :=
  if v ∈ S then -1 else 1

def bondSum (L : ℕ) (S : Finset (Fin (size L))) : ℝ :=
  ∑ i : Fin 3, ∑ v : Vertex L, spinAt S (label L v) * spinAt S (label L (v + direction L i))

def spinSum {N : ℕ} (S : Finset (Fin N)) : ℝ :=
  ∑ v, spinAt S v

def spinZ (K h : ℝ) (L : ℕ) : ℝ :=
  ∑ S : Finset (Fin (size L)), Real.exp (K * bondSum L S + h * spinSum S)

def pressure (K h : ℝ) (L : ℕ) : ℝ := Real.log (spinZ K h L) / size L

private theorem spinAt_compl {N : ℕ} (S : Finset (Fin N)) (v : Fin N) :
    spinAt Sᶜ v = -spinAt S v := by
  by_cases hv : v ∈ S <;> simp [spinAt, hv]

theorem spinZ_even (K h : ℝ) (L : ℕ) : spinZ K (-h) L = spinZ K h L := by
  unfold spinZ
  refine Finset.sum_nbij' (fun S => Sᶜ) (fun S => Sᶜ)
    (fun _ _ => mem_univ _) (fun _ _ => mem_univ _)
    (fun _ _ => compl_compl _) (fun _ _ => compl_compl _) ?_
  intro S _
  simp only [bondSum, spinSum, spinAt_compl, neg_neg, Finset.sum_neg_distrib,
    neg_mul, mul_neg]

private theorem spinSum_card {N : ℕ} (S : Finset (Fin N)) :
    spinSum S = (N : ℝ) - 2*S.card := by
  have he (v : Fin N) : spinAt S v = 1 - 2 * (if v ∈ S then (1:ℝ) else 0) := by
    by_cases hv : v ∈ S <;> norm_num [spinAt, hv]
  simp only [spinSum, he, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_filter]
  simp

private theorem bond_exp {N : ℕ} (S : Finset (Fin N)) (v w : Fin N) (K : ℝ) :
    Real.exp (K * (spinAt S v * spinAt S w - 1)) =
      bond (Real.exp (-2*K)) v w S := by
  by_cases hv : v ∈ S <;> by_cases hw : w ∈ S <;>
    norm_num [spinAt, bond, hv, hw] <;> ring_nf

theorem activity_exp (K : ℝ) (L : ℕ) (S : Finset (Fin (size L))) :
    activity (Real.exp (-2*K)) L S = Real.exp (K * (bondSum L S - 3 * size L)) := by
  unfold activity bondSum
  simp only [← bond_exp, ← Real.exp_sum, ← Finset.mul_sum, sum_sub_distrib,
    Finset.sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_ofNat]
  rfl

theorem spinZ_normalized (K h : ℝ) (L : ℕ) :
    spinZ K h L = Real.exp ((3*K+|h|) * size L) *
      partition (activity (Real.exp (-2*K)) L) (Real.exp (-2*|h|)) := by
  have he : spinZ K h L = spinZ K |h| L := by
    rcases le_total 0 h with hp | hn
    · rw [abs_of_nonneg hp]
    · rw [abs_of_nonpos hn, spinZ_even]
  rw [he, spinZ, partition, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro S _
  rw [activity_exp, spinSum_card, ← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]
  congr 1
  ring

theorem pressure_eq (K h : ℝ) (hK : 0 ≤ K) (L : ℕ) :
    pressure K h L = 3*K + |h| + (cubes K hK L).p (Real.exp (-2*|h|)) := by
  have hp : 0 < partition (activity (Real.exp (-2*K)) L) (Real.exp (-2*|h|)) :=
    (cubes K hK L).partition_pos (Real.exp_pos _).le
  have hs : (size L : ℝ) ≠ 0 := by exact_mod_cast (size_pos L).ne'
  rw [pressure, spinZ_normalized, Real.log_mul (Real.exp_pos _).ne' hp.ne',
    Real.log_exp, add_div, mul_div_cancel_right₀ _ hs]
  rfl

/-- Explicit local Fejér series for the thermodynamic limit. -/
def bulk (K h : ℝ) : ℝ :=
  let r := Real.exp (-2*|h|)
  let G := Local.localG (Real.exp (-2*K))
  3*K + |h| + (r - r^2/4 - ∑' k : ℕ, D G (k+2) * seriesWeight k r)

/-- The limit is taken along all side lengths starting at three. -/
theorem pressure_tendsto (K h : ℝ) (hK : 0 ≤ K) :
    Tendsto (pressure K h) atTop (𝓝 (bulk K h)) := by
  have hs := (cubes_cubicFamily K hK).stable
  have hr : Real.exp (-2*|h|) ∈ Set.Icc (0:ℝ) 1 :=
    ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (by nlinarith [abs_nonneg h])⟩
  obtain ⟨x, hx⟩ := hs.limit_exists hr
  have hsum := seriesRaw_hasSum_of_tendsto _ hr (fun k => (hs.bounds k).1)
    (hs.series_limit hr hx)
  unfold bulk
  dsimp only
  rw [hsum.tsum_eq, sub_sub_cancel]
  exact ((tendsto_const_nhds (x := 3*K+|h|)).add hx).congr'
    (Eventually.of_forall (fun L => (pressure_eq K h hK L).symm))

theorem bulk_zero (K : ℝ) :
    bulk K 0 = 3*K + (3/4 - ∑' k : ℕ, D (Local.localG (Real.exp (-2*K))) (k+2) /
      (((k:ℝ)+1)*(k+2)*(k+3))) := by
  simp only [bulk, abs_zero, mul_zero, add_zero, Real.exp_zero, one_pow, seriesWeight_one,
    mul_one_div, show (1:ℝ) - 1/4 = 3/4 by norm_num]

/-- Zero-field limit starting with the actual spin sum. -/
theorem pressure_zero_tendsto (K : ℝ) (hK : 0 ≤ K) :
    Tendsto (pressure K 0) atTop
      (𝓝 (3*K + (3/4 - ∑' k : ℕ, D (Local.localG (Real.exp (-2*K))) (k+2) /
        (((k:ℝ)+1)*(k+2)*(k+3))))) := by
  rw [← bulk_zero]
  exact pressure_tendsto K 0 hK

private theorem bulk_limit (K h : ℝ) (hK : 0 ≤ K) :
    Tendsto (fun L => (cubes K hK L).p (Real.exp (-2*|h|))) atTop
      (𝓝 (bulk K h - (3*K + |h|))) := by
  refine ((pressure_tendsto K h hK).sub (tendsto_const_nhds (x := 3*K + |h|))).congr' ?_
  filter_upwards with L
  simp only [pressure_eq K h hK L, add_sub_cancel_left]

/-- Geometric certificate for the bulk limit of cubic tori. -/
theorem bulk_interval (K h : ℝ) (hK : 0 ≤ K) (n : ℕ) (hn : 0 < n) :
    let r := Real.exp (-2*|h|)
    let G := Local.localG (Real.exp (-2*K))
    let u := 3*K + |h| + upper G n r
    0 ≤ u - bulk K h ∧ u - bulk K h ≤ 2*r^n/(n*(1+r^n)) := by
  have hr : Real.exp (-2*|h|) ∈ Set.Icc (0:ℝ) 1 :=
    ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (by nlinarith [abs_nonneg h])⟩
  have hi := (cubes_cubicFamily K hK).stable.interval hr (bulk_limit K h hK) hn
  unfold width at hi
  dsimp only
  constructor <;> linarith

/-- Explicit centered-series error at every coupling and real field. -/
theorem bulk_series_error (K h : ℝ) (hK : 0 ≤ K) (n : ℕ) :
    let r := Real.exp (-2*|h|)
    let G := Local.localG (Real.exp (-2*K))
    |bulk K h - (3*K + |h| + seriesPartial G n r)| ≤ seriesTail n r := by
  have hr : Real.exp (-2*|h|) ∈ Set.Icc (0:ℝ) 1 :=
    ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (by nlinarith [abs_nonneg h])⟩
  dsimp only
  rw [← sub_sub]
  exact (cubes_cubicFamily K hK).stable.series hr (bulk_limit K h hK) n

end IsingBounds.Torus
