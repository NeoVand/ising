import SlabFinal
import LocalMoment

/-! Slab estimates for the physical cubic lattice. -/
noncomputable section
namespace FieldParity.Local.Slabs
open IsingCover Finset Real Filter Topology IsingWind.Flat TilePressure
open scoped Classical
variable {κ h : ℝ}


variable {x : Cubic}

theorem two_bound (κ h : ℝ) (x : Cubic) : two κ h x ≤ 1 := by
  unfold two bulk
  apply ciSup_le
  intro Λ
  unfold momentAt
  split
  · exact (div_le_one (boxNet h (cubicK κ) Λ).Z_pos).mpr
      ((le_abs_self _).trans (sum_bound _ _))
  · exact zero_le_one

theorem oversize (hk : 0 < κ) (hh : 0 < h) (hx : x ≠ 0)
    {A : ℝ} (hA : axial hk hh.le + α h/512 ≤ α h*A)
    (k : ℕ) (F : Finset (Source x)) (hs : ∀ z ∈ F, A*k ≤ (z.val.sites.card:ℝ)) :
    ∑ z ∈ F, exp (axial hk hh.le * k) * z.val.weight κ h ≤
      2 * exp (-(α h/512)*k) := by
  have hp := (partial_moment hk.le hh.le hx F).trans
    ((mul_le_mul_of_nonneg_left (two_bound κ h x) (by norm_num : (0:ℝ) ≤ 2)).trans_eq
      (mul_one _))
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hp (exp_pos _).le)
  rw [sum_mul]
  apply sum_le_sum
  intro z hz
  have ht : exp (axial hk hh.le * k) ≤
      cosh (2*h)^z.val.sites.card * exp (-(α h/512)*k) := by
    rw [←exp_log (cosh_pos (2*h)),←exp_nat_mul,←exp_add,exp_le_exp]
    change axial hk hh.le * k ≤ z.val.sites.card * α h + _
    linarith only [mul_le_mul_of_nonneg_right hA (Nat.cast_nonneg k : (0:ℝ) ≤ k),
      mul_le_mul_of_nonneg_left (hs z hz) (α_nn h)]
  rw [tiltedWeight,mul_right_comm _ (z.val.weight κ h)]
  exact mul_le_mul_of_nonneg_right (ht.trans (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_left zero_le_one) (exp_pos _).le)) (z.val.pos_weight hk.le hh.le)

theorem total (hk : 0 < κ) (hh : 0 < h) (hx : x ≠ 0)
    {A : ℝ} (hA : axial hk hh.le + α h/512 ≤ α h*A)
    (k : ℕ) (event : Pattern → Prop)
    (small : ∀ F : Finset Pattern,
      (∀ P ∈ F, P.legal x 0 ∧ event P ∧ (P.sites.card:ℝ) ≤ A*k) →
      exp (axial hk hh.le * k) * (∑ P ∈ F, P.weight κ h) ≤ 2 * exp (-(α h/512)*k)) :
    let mass := fun z : Source x => if event z.val then
      exp (axial hk hh.le * k) * z.val.weight κ h else 0
    Summable mass ∧ (∑' z, mass z) ≤ 4 * exp (-(α h/512)*k) := by
  intro mass
  have hp (z : Source x) : 0 ≤ mass z := by
    unfold mass
    split
    · exact mul_nonneg (exp_pos _).le (z.val.pos_weight hk.le hh.le)
    exact le_rfl
  have hb (S : Finset (Source x)) : ∑ z ∈ S, mass z ≤ 4 * exp (-(α h/512)*k) := by
    let E := S.filter fun z => event z.val
    let p := fun z : Source x => (z.val.sites.card:ℝ) ≤ A*k
    have hs := small ((E.filter p).image Subtype.val) (by
      intro P hP
      obtain ⟨z,hz,rfl⟩ := mem_image.mp hP
      obtain ⟨he,hh'⟩ := mem_filter.mp hz
      exact ⟨z.property, (mem_filter.mp he).2,hh'⟩)
    have hl := oversize hk hh hx hA k (E.filter (fun z => ¬p z))
      (fun z hz => le_of_not_ge (mem_filter.mp hz).2)
    rw [sum_image Subtype.val_injective.injOn,mul_sum] at hs
    unfold mass
    rw [←sum_filter,←sum_filter_add_sum_filter_not E p]
    exact (add_le_add hs hl).trans_eq (by ring)
  have hs := summable_of_sum_le hp hb
  exact ⟨hs,hs.tsum_le_of_sum_le hb⟩

end FieldParity.Local.Slabs
#print axioms FieldParity.Local.Slabs.oversize
#print axioms FieldParity.Local.Slabs.total

