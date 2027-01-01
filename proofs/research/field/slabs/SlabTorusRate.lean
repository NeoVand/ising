import SlabTorusMoment

/-! Estimates on an arbitrary rectangular cubic torus with arbitrary seam displacement. -/
noncomputable section
namespace FieldParity.Local.Zero
open Finset IsingCover Real Filter Topology IsingWind.Flat TilePressure
open FieldGlue.Box FieldGlue.Close
open scoped Classical
variable {κ h : ℝ} {t a b R d : ℕ} [NeZero t] [NeZero a] [NeZero b]


theorem surface_small {z B : ℝ} (hz : 0 ≤ z) (hz' : z < 1) (hb : 0 ≤ B)
    {δ : ℕ → ℝ} (hδ : ∀ d, δ d ≤ B * z^d)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ d : ℕ in atTop, (sides (2*d)).card * δ d < ε := by
  have hs := (tendsto_pow_const_mul_const_pow_of_lt_one 2 hz hz').const_mul (150*B)
  rw [mul_zero] at hs
  filter_upwards [eventually_ge_atTop (1:ℕ),hs.eventually (gt_mem_nhds he)] with d hd hu
  apply lt_of_le_of_lt _ hu
  have h1 : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hcard : ((sides (2*d)).card:ℝ) ≤ (2*(2*(d:ℝ))+1)^2*6 := by
    exact_mod_cast sides_card (2*d)
  calc
    _ ≤ ((sides (2*d)).card:ℝ) * (B * z^d) :=
      mul_le_mul_of_nonneg_left (hδ _) (by positivity)
    _ ≤ ((5*(d:ℝ))^2*6) * (B * z^d) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      apply hcard.trans
      gcongr
      linarith
    _ = 150*B * ((d:ℝ)^2 * z^d) := by ring

theorem field_small (hh : 0 < h) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ d : ℕ in atTop, (sides (2*d)).card * cost h d < ε := by
  have hp : 1 < cosh (2*h) := one_lt_cosh.mpr (by positivity)
  apply surface_small (inv_nonneg.mpr (cosh_pos _).le) (inv_lt_one_of_one_lt₀ hp)
    (by norm_num : (0:ℝ) ≤ 4) _ he
  intro d
  rw [inv_pow,←div_eq_mul_inv]
  exact div_le_div_of_nonneg_left (by norm_num) (pow_pos (cosh_pos _) _)
    ((pow_le_pow_right₀ hp.le d.le_succ).trans (le_add_of_nonneg_left zero_le_one))

theorem fit_depth (A : Finset Cubic) :
    ∀ᶠ d : ℕ in atTop, ∀ u ∈ A, radius u + d + 1 ≤ 2*d := by
  filter_upwards [eventually_ge_atTop (A.sup (fun u => (radius u).toNat) + 1)] with d hd
  intro u hu
  have hm := le_sup (f:=fun u => (radius u).toNat) hu
  omega

theorem uniform_window (hk : 0 ≤ κ) (hh : 0 < h) (A : Finset Cubic)
    {ε : ℝ} (he : 0 < ε) :
    ∃ L : ℕ, ∀ {t a b : ℕ} [NeZero t] [NeZero a] [NeZero b], L < t → L < a → L < b →
      ∀ (w : Plane a b) (o : Pt t a b),
        |avg (lattice t w κ h) (A.image (torusMove w o)) - bulk h (cubicK κ) A| < ε := by
  obtain ⟨d,hd,hf⟩ := ((field_small hh he).and (fit_depth A)).exists
  refine ⟨2*(2*d+1),?_⟩
  intro t a b _ _ _ ht ha hb w o
  exact (torus_moment (d:=d) (A:=A) ht ha hb w o hk hh.le (fun u hu => by have := hf u hu; omega)).trans_lt hd

end FieldParity.Local.Zero
#print axioms FieldParity.Local.Zero.field_small
#print axioms FieldParity.Local.Zero.uniform_window

