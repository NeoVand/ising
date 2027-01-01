import CloseStrictDecay

/-! Charge both legs of a switched contact. This controls both the
omitted source mass and the error in its first-moment contact sum. -/
noncomputable section
namespace FieldParity.Local.Zero
open Finset IsingCover Real Filter Topology IsingWind.Flat TilePressure
open scoped Classical
variable {κ : ℝ} {r m n : ℕ} {x : Cubic}

theorem radial_gap {y : Cubic} (hy : y ∉ cube m) (x : Cubic) :
    (m:ℝ)+1-(radius x:ℝ) ≤ (radius (y-x) : ℝ) := by
  have hs (z : Cubic) : z ∈ cube (radius z).toNat :=
    (cube_mem _ _).mpr (by omega)
  have ha := World.plus (hs (y-x)) (hs x)
  rw [sub_add_cancel,cube_mem] at ha
  have ht (z : Cubic) : 0 ≤ radius z := by unfold radius; positivity
  rw [Nat.cast_add,Int.toNat_of_nonneg (ht _),Int.toNat_of_nonneg (ht _)] at ha
  rw [cube_mem] at hy
  exact_mod_cast (show (m:ℤ)+1-radius x ≤ radius (y-x) by omega)

def contactBudget (r m n : ℕ) (x : Cubic) :=
  budget (r+1) * exp (-(n:ℝ) - ((m:ℝ)+1-(radius x:ℝ))/(r+1:ℝ))

theorem outside_contact (hk : 0 < κ) (hf : passes κ r) (hm : n*(r+1) ≤ m)
    (x : Cubic) (s : Finset Cubic) (hout : ∀ y ∈ s, y ∉ cube m) :
    ∑ y ∈ s, contact κ 0 x y ≤ contactBudget r m n x := by
  have h := outside_sum hk.le hf n s (fun y hy h => hout y hy (World.sub hm h))
  rw [contactBudget,sub_eq_add_neg,exp_add,←mul_assoc,mul_comm]
  apply le_trans _ (mul_le_mul_of_nonneg_left h (exp_pos _).le)
  rw [mul_sum]
  apply sum_le_sum
  intro y hy
  apply mul_le_mul_of_nonneg_right _ (two_nonneg hk.le le_rfl y)
  apply (pair_exponential hk hf y x).trans
  rw [neg_div]
  exact exp_le_exp.mpr (neg_le_neg (div_le_div_of_nonneg_right
    (radial_gap (hout y hy) x) (by positivity)))

theorem remainder_both (hk : 0 < κ) (hf : passes κ r) (hx : x ≠ 0)
    (hm : n*(r+1) ≤ m) :
    0 ≤ C 0 (cubicK κ) x 0 - partialMass κ 0 x m ∧
    C 0 (cubicK κ) x 0 - partialMass κ 0 x m ≤ contactBudget r m n x :=
  ⟨sub_nonneg.mpr (partial_le hk.le le_rfl hx m),
    (shell_bound hk.le le_rfl hx m).trans
      (outside_contact hk hf hm x (shell m) (fun _ hy => (mem_sdiff.mp hy).2))⟩

theorem sum_remainder {f : Cubic → ℝ} {B : ℝ} (hs : Summable f)
    (ht : ∀ s : Finset Cubic, (∀ y ∈ s, y ∉ cube m) → ∑ y ∈ s, f y ≤ B) :
    (∑' y, f y) - ∑ y ∈ cube m, f y ≤ B := by
  have hv : Tendsto (fun s : Finset Cubic => ∑ y ∈ s, f y) atTop (𝓝 (∑' y, f y)) := hs.hasSum
  apply le_of_tendsto (hv.sub_const (∑ y ∈ cube m, f y))
  filter_upwards [eventually_ge_atTop (cube m)] with s hs
  have hu := ht (s \ cube m) (fun _ hy => (mem_sdiff.mp hy).2)
  rw [←sum_sdiff_eq_sub hs]
  exact hu

theorem susceptibility_remainder (hk : 0 ≤ κ) (hf : passes κ r) (hm : n*(r+1) ≤ m) :
    (∑' y, two κ 0 y) - ∑ y ∈ cube m, two κ 0 y ≤ budget (r+1) * exp (-(n:ℝ)) :=
  sum_remainder (susceptibility hk hf).1 fun s ht =>
    outside_sum hk hf n s (fun y hy h => ht y hy (World.sub hm h))

theorem first_moment_remainder (hk : 0 < κ) (hf : passes κ r) (hx : x ≠ 0)
    (hm : n*(r+1) ≤ m) :
    (∑' z : Source x, (z.val.sites.card:ℝ) * z.val.weight κ 0) -
      ∑ y ∈ cube m, contact κ 0 x y ≤ contactBudget r m n x := by
  have hs := (susceptibility hk.le hf).1
  rw [(bulk_first_moment hk.le hx hs).tsum_eq]
  exact sum_remainder (bulk_contact_summable hk.le hs x) (outside_contact hk hf hm x)

end FieldParity.Local.Zero
#print axioms FieldParity.Local.Zero.remainder_both
#print axioms FieldParity.Local.Zero.susceptibility_remainder
#print axioms FieldParity.Local.Zero.first_moment_remainder
