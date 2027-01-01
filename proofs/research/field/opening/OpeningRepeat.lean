import OpeningCone

/-! Tube and double cone estimates on the entire repeated support.
All radii here are in lattice units. -/
noncomputable section
open IsingCover IsingCover.Graph FieldParity Finset
open scoped Classical
namespace Opening
variable {V X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {p : V → X} {z : V → ℤ} {B r γ : ℝ} {w : X} {D C : Finset V}
  {x : V} {n s : ℤ}

def Narrow (p : V → X) (w : X) (r : ℝ) (D : Finset V) :=
  ‖w‖ ≤ r ∧ ∀ x ∈ D, ‖p x‖ ≤ 2*r

def copies (p : V → X) (w : X) (x : V) (j : ℤ) := p x + (j:ℝ) • w
def altitude (z : V → ℤ) (n : ℤ) (x : V) (j : ℤ) : ℝ := z x + (j:ℝ)*n

def Tube (p : V → X) (z : V → ℤ) (w : X) (n : ℤ) (γ : ℝ) (D : Finset V) :=
  ∀ x ∈ D, ∀ j, ‖copies p w x j - (altitude z n x j / n) • w‖ ≤ γ

def Lasting (p : V → X) (z : V → ℤ) (w : X) (n : ℤ) (B : ℝ) (D : Finset V) :=
  D.filter fun x => ∀ y ∈ D, ∀ j,
    ‖copies p w y j - p x‖ ≤ B * |altitude z n y j - (z x:ℝ)|

theorem Narrow.tube (h : Narrow p w r D) (hz : ∀ v, 0 ≤ z v ∧ z v < n)
    (hr : 3*r ≤ γ) : Tube p z w n γ D := by
  intro x hx j
  have ha : (0:ℝ) ≤ z x := by exact_mod_cast (hz x).1
  have hb : (z x:ℝ) < n := by exact_mod_cast (hz x).2
  have hn := ha.trans_lt hb
  have he : altitude z n x j / n = (z x:ℝ)/n + j := by
    unfold altitude
    field_simp
  rw [copies,he,add_smul,add_sub_add_right_eq_sub]
  apply (norm_sub_le _ _).trans
  rw [norm_smul,Real.norm_of_nonneg (div_nonneg ha hn.le)]
  have hw := mul_le_of_le_one_left (norm_nonneg w) ((div_le_one hn).mpr hb.le)
  linarith [h.2 x hx,h.1]

omit [NormedSpace ℝ X] [NormedAddCommGroup X] in
theorem vertical_room (hz : ∀ v, 0 ≤ z v ∧ z v < n) (hx : middle z n s x)
    (hs : 5*r ≤ (s:ℝ)) (hn : r ≤ (n:ℝ)) (y : V) (j : ℤ) (hj : j ≠ 0) :
    4*r + |(j:ℝ)| * r ≤ |altitude z n y j - (z x:ℝ)| := by
  have hy : 0 ≤ (z y:ℝ) := by exact_mod_cast (hz y).1
  have hy' : (z y:ℝ) ≤ n := by exact_mod_cast (hz y).2.le
  have hl : (s:ℝ) ≤ z x := by exact_mod_cast hx.1
  have hr : (z x:ℝ)+s ≤ n := by exact_mod_cast hx.2.le
  unfold altitude
  by_cases hp : 1 ≤ j
  · have hp' : (1:ℝ) ≤ j := by exact_mod_cast hp
    rw [abs_of_nonneg (zero_le_one.trans hp')]
    apply le_trans _ (le_abs_self _)
    nlinarith [mul_le_mul_of_nonneg_left hn (sub_nonneg.mpr hp')]
  · have hm : (1:ℝ) ≤ -(j:ℝ) := by exact_mod_cast (show 1 ≤ -j by omega)
    rw [abs_of_nonpos (by linarith : (j:ℝ) ≤ 0)]
    apply le_trans _ (neg_le_abs _)
    nlinarith [mul_le_mul_of_nonneg_left hn (sub_nonneg.mpr hm)]

theorem Narrow.persist (h : Narrow p w r D) (hz : ∀ v, 0 ≤ z v ∧ z v < n)
    (hs : 5*r ≤ (s:ℝ)) (hn : r ≤ (n:ℝ)) (hB : 1 ≤ B)
    (hd : D ⊆ C) (ho : core p z n s B C ⊆ D) :
    core p z n s B C ⊆ Lasting p z w n B D := by
  intro x hx
  refine mem_filter.mpr ⟨ho hx,?_⟩
  intro y hy j
  obtain ⟨ht,hm⟩ := in_core.mp hx
  by_cases hj : j = 0
  · simpa [copies,altitude,hj] using ht.2 y (hd hy)
  apply le_trans _ (le_mul_of_one_le_left (abs_nonneg _) hB)
  apply le_trans _ (vertical_room hz hm hs hn y j hj)
  unfold copies
  apply (norm_sub_le _ _).trans
  apply (add_le_add_left (norm_add_le _ _) _).trans
  rw [norm_smul,Real.norm_eq_abs]
  linarith [h.2 y hy,h.2 x (ho hx),mul_le_mul_of_nonneg_left h.1 (abs_nonneg (j:ℝ))]

end Opening
#print axioms Opening.Narrow.tube
#print axioms Opening.vertical_room
#print axioms Opening.Narrow.persist
