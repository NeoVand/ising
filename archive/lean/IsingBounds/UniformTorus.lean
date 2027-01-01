import IsingBounds.TorusPhysics
import IsingBounds.Uniform

/-!
# Uniform estimates on the cubic lattice

Compactify the bond variable u = exp(-2K) by including zero. The finite
box at u = 0 is legitimate even though the insertion rule contains u⁻¹.
Evaluate each moment in one fixed sufficiently large box. Newton's
recursion proves continuity at zero, and density extends stabilization.
The sole additional hypothesis in the uniform results is continuity of
the spontaneous magnetization on this compact interval.
-/
noncomputable section
open Filter Topology
namespace IsingBounds.Torus
open Local

abbrev BondParameter := Set.Icc (0:ℝ) 1

def closedBoxes (u : BondParameter) (L : ℕ) : Box :=
  (activity_ferro u.2.1 u.2.2 L).box (size_pos L)

private theorem coeff_continuous (L k : ℕ) :
    Continuous (fun u => (closedBoxes u L).coeff k) := by
  change Continuous (fun u : BondParameter =>
    ∑ S : Finset (Fin (size L)), if S.card = k then activity u L S else 0)
  apply continuous_finsetSum
  intro S _
  by_cases h : S.card = k
  · simp only [h, ite_true, activity]
    apply continuous_finsetProd
    intro i _
    apply continuous_finsetProd
    intro v _
    unfold bond
    split
    · exact continuous_const
    · exact continuous_subtype_val
  · simp only [ite_eq_right h]
    exact continuous_const

private theorem moment_continuous (L k : ℕ) :
    Continuous (fun u => (closedBoxes u L).G k) := by
  cases k with
  | zero =>
    have he : ∀ b : Box, b.G 0 = 1 := fun b => by simpa [Box.G, moment] using b.w_sum
    simp only [he]
    exact continuous_const
  | succ k =>
    induction k using Nat.strong_induction_on with
    | h k ih =>
      simp_rw [Box.newton_recursion _ k]
      apply Continuous.sub
      · exact ((continuous_const.mul (coeff_continuous L (k+1))).neg).div_const (size L:ℝ)
      · apply continuous_finsetSum
        intro i hi
        exact (ih i (Finset.mem_range.mp hi)).mul (coeff_continuous L _)

private def scale (j : ℕ) : ℕ := (chart_inj (scope j {0})).exists.choose

/-- Continuous extension through the zero-temperature endpoint. -/
def closedG (u : BondParameter) (j : ℕ) : ℝ := (closedBoxes u (scale j)).G j

theorem closedG_continuous (j : ℕ) : Continuous (fun u => closedG u j) :=
  moment_continuous _ _

private theorem local_at_scale (u : BondParameter) (hu : 0 < (u:ℝ)) (j L : ℕ)
    (hL : ∀ v, Set.InjOn (chart L v) ↑(scope j {0})) :
    (closedBoxes u L).G j = localG u j := by
  apply G_eq_localG
  intro v
  exact ⟨chart L v, chart_zero L v, hL v, fun x _ S hx => chart_cost hu L v x S hx⟩

theorem closedG_eq (u : BondParameter) (hu : 0 < (u:ℝ)) : closedG u = localG u := by
  funext j
  exact local_at_scale u hu j (scale j) (chart_inj (scope j {0})).exists.choose_spec

private theorem positive_dense (u : BondParameter) :
    u ∈ closure {v : BondParameter | 0 < (v:ℝ)} := by
  let s := {v : BondParameter | 0 < (v:ℝ)}
  have hh : u ∈ closure s := by
    rw [closure_subtype]
    have hi : Subtype.val '' s = Set.Ioc (0:ℝ) 1 := by
      ext x
      constructor
      · rintro ⟨v,hv,rfl⟩
        exact ⟨hv,v.2.2⟩
      · intro hx
        exact ⟨⟨x,hx.1.le,hx.2⟩, hx.1, rfl⟩
    rw [hi, closure_Ioc zero_ne_one]
    exact u.2
  exact hh

theorem closed_stable (u : BondParameter) : Stable (closedBoxes u) (closedG u) := by
  intro j
  filter_upwards [chart_inj (scope j {0})] with L hL
  let s := {v : BondParameter | 0 < (v:ℝ)}
  have hh : u ∈ closure s := positive_dense u
  refine closure_minimal (s := s) ?_
    (isClosed_eq (moment_continuous L j) (closedG_continuous j)) hh
  intro v hv
  exact (local_at_scale v hv j L hL).trans (congrFun (closedG_eq v hv) j).symm

/-- Spontaneous magnetization with the prescribed endpoint value at K = ∞. -/
def compactMag (u : BondParameter) : ℝ :=
  if (u:ℝ) = 0 then 1 else spontaneous (localG u)

private theorem le_interior (u : BondParameter) {t : ℝ} (ht : t ∈ Set.Ioo (0:ℝ) 1) :
    spontaneous (closedG u) ≤ bulkMag (closedG u) t := by
  apply le_of_tendsto (closed_stable u).mag_boundary
  filter_upwards [Ioo_mem_nhdsLT ht.2] with s hs
  exact (closed_stable u).magAntitone ht ⟨ht.1.trans hs.1, hs.2⟩ hs.1.le

/-- At zero bond weight, continuity of the prescribed extension and
the universal bound on magnetization force the same endpoint value. -/
theorem compactMag_eq (hm : Continuous compactMag) (u : BondParameter) :
    compactMag u = spontaneous (closedG u) := by
  by_cases hu : 0 < (u:ℝ)
  · rw [compactMag, ite_eq_right hu.ne', closedG_eq u hu]
  have hu0 : (u:ℝ) = 0 := le_antisymm (le_of_not_gt hu) u.2.1
  apply le_antisymm
  · apply ge_of_tendsto (closed_stable u).mag_boundary
    filter_upwards [Ioo_mem_nhdsLT (show (0:ℝ) < 1 by norm_num)] with t ht
    refine closure_minimal ?_
      (isClosed_le hm (bulkMag_continuous closed_stable closedG_continuous ht)) (positive_dense u)
    intro v hv
    have hv' : 0 < (v:ℝ) := hv
    change compactMag v ≤ bulkMag (closedG v) t
    rw [compactMag, ite_eq_right hv'.ne', ← closedG_eq v hv']
    exact le_interior v ht
  · rw [compactMag, ite_eq_left hu0]
    exact (closed_stable u).spontaneous_bounds.2

theorem spontaneous_continuous (hm : Continuous compactMag) :
    Continuous (fun u => spontaneous (closedG u)) := hm.congr (compactMag_eq hm)

def parameter (K : ℝ) (hK : 0 ≤ K) : BondParameter :=
  ⟨Real.exp (-2*K), (Real.exp_pos _).le, Real.exp_le_one_iff.mpr (by linarith)⟩

theorem closedG_physical (K : ℝ) (hK : 0 ≤ K) :
    closedG (parameter K hK) = localG (Real.exp (-2*K)) :=
  closedG_eq _ (Real.exp_pos _)

private theorem reduced_limit (K h : ℝ) (hK : 0 ≤ K) :
    Tendsto (fun L => (closedBoxes (parameter K hK) L).p (Real.exp (-2*|h|))) atTop
      (𝓝 (bulk K h - (3*K + |h|))) := by
  refine ((pressure_tendsto K h hK).sub (tendsto_const_nhds (x := 3*K + |h|))).congr' ?_
  filter_upwards with L
  simp only [pressure_eq K h hK L, add_sub_cancel_left]
  rfl

section Uniform
variable (hm : Continuous compactMag)
include hm

/-- Uniform Fejér extraction over every finite ferromagnetic coupling. -/
theorem uniform_bulk_fejer :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ K : ℝ, 0 ≤ K →
      let G := localG (Real.exp (-2*K))
      |D G n / n - spontaneous G| < ε := by
  intro ε hε
  filter_upwards [uniform_fejer closed_stable closedG_continuous
    (spontaneous_continuous hm) ε hε] with n hn K hK
  simpa only [closedG_physical] using hn (parameter K hK)

/-- Uniform corrected pressure error for the actual cubic Ising spin sum,
with all real fields and all nonnegative finite couplings. -/
theorem uniform_bulk_correction :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ K h : ℝ, 0 ≤ K →
      let G := localG (Real.exp (-2*K))
      let r := Real.exp (-2*|h|)
      ((n:ℝ)+1) * |bulk K h - (3*K + |h| + corrected G n r)| < ε := by
  intro ε hε
  filter_upwards [uniform_correction closed_stable closedG_continuous
    (spontaneous_continuous hm) ε hε] with n hn K h hK
  have hr : Real.exp (-2*|h|) ∈ Set.Icc (0:ℝ) 1 :=
    ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (by nlinarith [abs_nonneg h])⟩
  dsimp only
  rw [← sub_sub]
  simpa only [closedG_physical] using hn _ _ hr _ (reduced_limit K h hK)

/-- Uniform leading error of the uncorrected positive pressure sum. -/
theorem uniform_bulk_raw :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ K : ℝ, 0 ≤ K →
      let G := localG (Real.exp (-2*K))
      |((n:ℝ)+1) * (3*K + fillTail G 0 n 1 - bulk K 0) - spontaneous G| < ε := by
  intro ε hε
  filter_upwards [uniform_raw_limit closed_stable closedG_continuous
    (spontaneous_continuous hm) ε hε] with n hn K hK
  have hp := reduced_limit K 0 hK
  simp only [abs_zero, mul_zero, Real.exp_zero, add_zero] at hp
  have he := hn _ _ hp
  rw [closedG_physical, sub_sub_eq_add_sub, add_comm (fillTail _ _ _ _)] at he
  exact he

end Uniform
end IsingBounds.Torus
