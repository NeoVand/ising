import SlabUniform
import CloseStrictDecay
import ZeroResults
import ConeProfile

/-! Necessity of uniform decay, from control of undiluted zero-field cubes alone. -/
noncomputable section
namespace FieldParity.Local.Zero
open Finset IsingCover Real Filter Topology IsingWind.Flat TilePressure
open scoped Classical
variable {κ c : ℝ}

theorem radial_summable (hc : 0 < c) {K : ℝ} {f : Cubic → ℝ}
    (hn : ∀ x, 0 ≤ f x) (hb : ∀ x, f x ≤ K * exp (-c * (radius x:ℝ))) :
    Summable f := by
  let g : Cubic → ℤ × ℤ × ℤ := fun x => (x 0, x 1, x 2)
  have hi : Function.Injective g := by
    intro x y he
    simp only [g,Prod.mk.injEq] at he
    ext i
    fin_cases i <;> simp [he]
  have hp : ∀ x, 0 ≤ ConeMass.kernel (c/3) x := fun _ => (exp_pos _).le
  have hs := ConeMass.summable (show 0 < c/3 by positivity)
  have hm := hs.mul_of_nonneg (hs.mul_of_nonneg hs hp hp) hp
    (fun _ => mul_nonneg (hp _) (hp _))
  apply Summable.of_nonneg_of_le hn _ ((hm.comp_injective hi).mul_left K)
  intro x
  have hk := nonneg_of_mul_nonneg_left ((hn x).trans (hb x)) (exp_pos _)
  apply (hb x).trans
  apply mul_le_mul_of_nonneg_left _ hk
  simp only [Function.comp_apply,g,ConeMass.kernel,←exp_add,exp_le_exp]
  have h : |(x 0:ℝ)| + |(x 1:ℝ)| + |(x 2:ℝ)| ≤ 3 * (radius x:ℝ) := by
    exact_mod_cast (show |x 0| + |x 1| + |x 2| ≤ 3 * radius x by unfold radius; omega)
  linarith only [mul_le_mul_of_nonneg_left h hc.le]

theorem control_bulk (hk : 0 ≤ κ) (hc : 0 < c)
    (ht : ∀ᶠ r in atTop, Control (boxNet 0 (cubicK κ) (cube r)) c)
    (x : Cubic) : two κ 0 x ≤ exp 1 * exp (-c * (radius x:ℝ)) := by
  have he : two κ 0 x = C 0 (cubicK κ) x 0 := by
    rw [two,C,singleton_vanishes hk,zero_mul,sub_zero]
  rw [he,←exp_add]
  apply le_of_tendsto ((limit_C 0 (cubicK κ) le_rfl (cubic_pos hk) x 0).comp cube_exhausts)
  filter_upwards [ht,cube_exhausts.eventually (eventually_ge_atTop ({x,0}:Finset Cubic))]
    with r hr hΛ
  obtain ⟨hx,h0⟩ := insert_subset_iff.mp hΛ
  have hz := singleton_subset_iff.mp h0
  rw [Function.comp_apply,same_box _ _ hx hz]
  let p : cube r → ℤ := fun y => radius y.val
  have hH : Height (boxNet 0 (cubicK κ) (cube r)) p := by
    intro e he
    have ha := radius_step e.1.val e.2.val (κ:=κ) he
    change radius e.1.val ≤ radius e.2.val + 1 ∧ radius e.2.val ≤ radius e.1.val + 1
    omega
  have hd : p ⟨0,hz⟩ + (radius x).toNat ≤ p ⟨x,hx⟩ := by
    have hnn := abs_nonneg (x 0)
    simp only [p,radius,Pi.zero_apply,abs_zero,max_self]
    omega
  apply (hr.spin (fun e => cubic_pos hk e.1.val e.2.val) (fun _ => le_rfl) hH hd).2.trans
  have hv : (radius x:ℝ) ≤ ((radius x).toNat:ℝ) := by exact_mod_cast Int.self_le_toNat _
  rw [exp_le_exp]
  linarith only [hc,mul_le_mul_of_nonneg_left hv hc.le]

theorem finite_iff_cube_control (hk : 0 ≤ κ) :
    Summable (two κ 0) ↔ ∃ c > 0, ∀ᶠ r in atTop,
      Control (boxNet 0 (cubicK κ) (cube r)) c := by
  constructor
  · intro hs
    obtain ⟨r,d,H⟩ := (finite_iff hk).mp hs
    exact ⟨d,H.pos,Eventually.of_forall fun n => H.free_control hk le_rfl (cube n)⟩
  rintro ⟨d,hd,H⟩
  exact radial_summable hd (two_nonneg hk le_rfl) (control_bulk hk hd H)

end FieldParity.Local.Zero
#print axioms FieldParity.Local.Zero.radial_summable
#print axioms FieldParity.Local.Zero.control_bulk
#print axioms FieldParity.Local.Zero.finite_iff_cube_control

