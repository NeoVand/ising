import GluePacket
/-! Actual rectangular cubic graph with the seam displaced by w. The
axial edge at i points to i-w across the seam. -/
noncomputable section
namespace FieldGlue.Box
open Finset IsingCover IsingBand
abbrev Plane (r s : ℕ) := Fin r × Fin s
abbrev Pt (t r s : ℕ) := Fin t × Plane r s
abbrev Edge (t r s : ℕ) := Pt t r s × Fin 3
variable {t r s : ℕ} [NeZero t] [NeZero r] [NeZero s]

def advance (w : Plane r s) (p : Pt t r s) (i : Fin 3) : Pt t r s :=
  ![(p.1+1, if p.1+1=0 then p.2-w else p.2),
    (p.1,p.2+(1,0)),(p.1,p.2+(0,1))] i

def lattice (t : ℕ) [NeZero t] (w : Plane r s) (k h : ℝ) :
    Graph (Pt t r s) (Edge t r s) where
  src e := e.1
  dst e := advance w e.1 e.2
  K _ := k
  h _ := h

def cut (t r s : ℕ) [NeZero t] : Mask (Edge t r s) :=
  fun e => decide (e.2 = 0 ∧ e.1.1+1=0)

theorem card (t r s : ℕ) : Fintype.card (Pt t r s) = t*r*s := by
  simp [Pt,Plane,mul_assoc]

omit [NeZero r] [NeZero s] in
theorem plus_one (j : Fin t) : (j+1).val = (j.val+1)%t := by
  change (j.val+1%t)%t = _
  rw [Nat.add_mod_mod]

omit [NeZero r] [NeZero s] in
theorem cross (j b : Fin t) (_hj : j ≠ b) (hj' : j+1 ≠ b) :
    decide (j+1 = 0) = xor (decide (j < b)) (decide (j+1 < b)) := by
  have he := plus_one j
  have hz : (0 : Fin t).val = 0 := rfl
  by_cases h : j.val + 1 < t
  · rw [Nat.mod_eq_of_lt h] at he
    by_cases h' : j < b
    · simp [show j+1≠0 by omega,h',show j+1 < b by omega]
    · simp [show j+1≠0 by omega,h',show ¬j+1 < b by omega]
  · have ht : j.val + 1 = t := by omega
    rw [ht,Nat.mod_self] at he
    simp [show j+1=0 by omega,show ¬j < b by omega,show 0 < b by omega]

theorem small (w : Plane r s) (k h : ℝ) :
    FieldColor.Local (lattice t w k h) (cut t r s) t := by
  intro D hd
  obtain ⟨b,hb⟩ : ∃ b : Fin t, b ∉ D.image Prod.fst := by
    by_contra! he
    have hh := card_le_card (show univ ⊆ D.image Prod.fst from fun i _ => he i)
    rw [card_univ,Fintype.card_fin] at hh
    exact not_le.mpr hd (hh.trans card_image_le)
  have ha p (hp : p ∈ D) : p.1 ≠ b := fun he => hb (mem_image.mpr ⟨p,hp,he⟩)
  refine ⟨fun p => decide (p.1 < b),?_⟩
  rintro ⟨p,i⟩ hp hq
  have hu := ha _ hq
  fin_cases i
  · change decide ((0 : Fin 3)=0 ∧ p.1+1=0) =
      xor (decide (p.1 < b)) (decide (p.1+1 < b))
    simpa using cross p.1 b (ha _ hp) hu
  · simp [cut,lattice,advance]; rfl
  · simp [cut,lattice,advance]; rfl

end FieldGlue.Box
#print axioms FieldGlue.Box.card
#print axioms FieldGlue.Box.plus_one
#print axioms FieldGlue.Box.cross
#print axioms FieldGlue.Box.small

