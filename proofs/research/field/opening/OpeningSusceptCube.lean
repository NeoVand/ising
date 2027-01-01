import OpeningSusceptWalk

/-! Vertex degrees and exponential tilting in an arbitrary finite set
of the simple cubic lattice. -/
noncomputable section
namespace FieldParity.Local.Suscept
open IsingCover IsingCover.Graph Finset Real IsingWind.Flat TilePressure
open scoped Classical

variable {Λ : Finset Cubic} {κ d : ℝ}

def nearest (x : Cubic) (i : Fin 3 × Bool) : Cubic × Cubic :=
  if i.2 then (x,x+axis i.1) else (x-axis i.1,x)

theorem degree (u : Λ) :
    (fan (boxNet 0 (cubicK κ) Λ) univ u).card ≤ 6 := by
  let f : Λ × Λ → Cubic × Cubic := fun e => (e.1.val,e.2.val)
  have hi : Function.Injective f := by
    intro e e' he
    exact Prod.ext (Subtype.ext (congrArg Prod.fst he)) (Subtype.ext (congrArg Prod.snd he))
  have hs : (fan (boxNet 0 (cubicK κ) Λ) univ u).image f ⊆ univ.image (nearest u.val) := by
    intro e he
    obtain ⟨⟨x,y⟩,hx,rfl⟩ := mem_image.mp he
    obtain ⟨hn,hv⟩ := (mem_filter.mp hx).2
    change cubicK κ x.val y.val ≠ 0 at hn
    change x = u ∨ y = u at hv
    have he : ∃ j, y.val = x.val + axis j := by
      by_contra h
      simp [cubicK,h] at hn
    obtain ⟨j,hj⟩ := he
    rcases hv with rfl|rfl
    · exact mem_image.mpr ⟨(j,true),mem_univ _,by simp [nearest,f,hj]⟩
    · exact mem_image.mpr ⟨(j,false),mem_univ _,by simp [nearest,f,hj]⟩
  have hc := (card_le_card hs).trans card_image_le
  simpa [card_image_of_injective _ hi] using hc

def tilt (d : ℝ) (x : Cubic) := exp (d * (taxicab x:ℝ))

theorem rise (hd : 0 ≤ d) (i : Λ × Λ)
    (hi : (boxNet 0 (cubicK κ) Λ).K i ≠ 0) (x y : Λ)
    (hj : joins (boxNet 0 (cubicK κ) Λ) i x y) :
    tilt d y.val ≤ exp d * tilt d x.val := by
  have hs := cubic_step κ i.1.val i.2.val hi
  change (i.1 = x ∧ i.2 = y) ∨ (i.1 = y ∧ i.2 = x) at hj
  have he : taxicab y.val ≤ taxicab x.val + 1 := by
    rcases hj with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact hs.2
    · exact hs.1
  have he' : (taxicab y.val:ℝ) ≤ (taxicab x.val:ℝ) + 1 := by exact_mod_cast he
  rw [tilt,tilt,← exp_add]
  exact exp_le_exp.mpr (by linarith [mul_le_mul_of_nonneg_left he' hd])

theorem cube_bound (hk : 0 ≤ κ) (hd : 0 ≤ d) (hs : 5*tanh κ * exp d < 1)
    (h0 : (0:Cubic) ∈ Λ) :
    (∑ y : Λ, tilt d y.val * avg (boxNet 0 (cubicK κ) Λ) (pair ⟨0,h0⟩ y)) ≤
      1 + 6 * tail κ (exp d) := by
  have hK (e : Λ × Λ) (he : (boxNet 0 (cubicK κ) Λ).K e ≠ 0) :
      (boxNet 0 (cubicK κ) Λ).K e = κ := by
    change cubicK κ e.1.val e.2.val ≠ 0 at he
    change cubicK κ e.1.val e.2.val = κ
    unfold cubicK at he ⊢
    split <;> simp_all
  have h := full_row _ hK hk (fun _ => rfl) degree
    (w := fun y : Λ => tilt d y.val) (fun _ => (exp_pos _).le)
    (exp_pos d).le (rise hd) hs ⟨0,h0⟩
  simpa only [show tilt d 0 = 1 by simp [tilt,taxicab],mul_one] using h

end FieldParity.Local.Suscept
#print axioms FieldParity.Local.Suscept.degree
#print axioms FieldParity.Local.Suscept.rise
#print axioms FieldParity.Local.Suscept.cube_bound
