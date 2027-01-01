import OpeningRepeat

/-! Short periods cannot enter the lifted edge differences. Coordinates
of the repeated chart distinguish both the physical site and the sheet. -/
noncomputable section
open IsingCover IsingCover.Graph FieldParity Finset
open scoped Classical
namespace Opening

variable {V E X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {p : V → X} {z : V → ℤ} {r : ℝ} {w : X} {n : ℤ}
  {G : Graph V E} {u : V} {b : StateOn E} {f : Mask E}
  {d : E → X} {P : AddSubgroup X}

def Coherent (G : Graph V E) (b : StateOn E) (f : Mask E)
    (p : V → X) (w : X) (d : E → X) :=
  ∀ e, active b e = true → copies p w (G.dst e) (bit (f e)) = p (G.src e) + d e

structure Modulo (G : Graph V E) (b : StateOn E) (f : Mask E)
    (p : V → X) (w : X) (d : E → X) (P : AddSubgroup X) (n : ℤ) : Prop where
  periods : ∀ a ∈ P, a ≠ 0 → (n:ℝ)/2 ≤ ‖a‖
  unit : ∀ e, ‖d e‖ ≤ 1
  bonds : ∀ e, active b e = true →
    copies p w (G.dst e) (bit (f e)) - (p (G.src e) + d e) ∈ P

theorem Modulo.lift [Fintype V] (h : Modulo G b f p w d P n)
    (hb : Spans G b u) (hn : Narrow p w r (body G b u)) (hr : 5*r+1 < (n:ℝ)/2) :
    Coherent G b f p w d := by
  intro e he
  obtain ⟨ha,hc⟩ := hb.endpoints e he
  by_contra ne
  have h₁ := h.periods _ (h.bonds e he) (sub_ne_zero.mpr ne)
  have hs : ‖(bit (f e):ℝ) • w‖ ≤ r := by
    cases f e
    · simp [bit,(norm_nonneg w).trans hn.1]
    · simpa [bit] using hn.1
  unfold copies at h₁
  have hu := (h₁.trans (norm_sub_le _ _)).trans
    (add_le_add (norm_add_le _ _) (norm_add_le _ _))
  linarith [hn.2 _ ha,hn.2 _ hc,h.unit e]

def point (p : V → X) (z : V → ℤ) (w : X) (n : ℤ) (y : V × ℤ) :=
  (copies p w y.1 y.2,z y.1 + y.2*n)

theorem Chart.injective (hp : Chart p z) (hz : ∀ v, 0 ≤ z v ∧ z v < n) (w : X) :
    Function.Injective (point p z w n) := by
  rintro ⟨a,i⟩ ⟨b,j⟩ h
  simp only [point,Prod.mk.injEq] at h
  have ha := hz a
  have hb := hz b
  have hn : 0 ≤ n := by omega
  have he : i = j := by
    rcases lt_trichotomy i j with hlt|he|hgt
    · have hi := mul_le_mul_of_nonneg_right (show i+1 ≤ j by omega) hn
      rw [add_mul,one_mul] at hi
      omega
    · exact he
    · have hi := mul_le_mul_of_nonneg_right (show j+1 ≤ i by omega) hn
      rw [add_mul,one_mul] at hi
      omega
  subst j
  exact Prod.ext (hp _ _ (add_right_cancel h.2) (add_right_cancel h.1)) rfl

theorem Coherent.translate (hc : Coherent G b f p w d)
    (x y : V × ℤ) (h : Bond G b f x y) :
    ∃ e, active b e = true ∧ copies p w y.1 y.2 = copies p w x.1 x.2 + d e := by
  obtain ⟨e,ha,hx,hy,hk⟩ := h
  refine ⟨e,ha,?_⟩
  rw [hx,hy,hk,copies,Int.cast_add,add_smul,add_comm ((x.2:ℝ) • w),← add_assoc,
    show p (G.dst e) + (bit (f e):ℝ) • w = _ from hc _ ha]
  unfold copies
  rw [add_right_comm]

end Opening
#print axioms Opening.Modulo.lift
#print axioms Opening.Chart.injective
#print axioms Opening.Coherent.translate
