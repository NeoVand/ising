import CyclicCover
import CyclicProduct

/-! Consecutive windows and the exact reweighted partition sum. -/
noncomputable section
open Real Finset
open scoped Classical
namespace IsingCyclic

variable {M : ℕ} [NeZero M]

def tile (M R : ℕ) [NeZero M] (j : Fin (M/R)) : Fin M :=
  ⟨j.val * R,by
    have hr : 0 < R := Nat.pos_of_ne_zero (by intro h; have := j.isLt; simp [h] at this)
    have h := (Nat.le_div_iff_mul_le hr).mp j.isLt
    rw [Nat.succ_mul] at h
    omega⟩

def tiles (M R : ℕ) [NeZero M] := univ.image (tile M R)

theorem tiles_size {R : ℕ} (hr : 0 < R) :
    (tiles M R).card = M/R := by
  have hi : Function.Injective (tile M R) := by
    intro t u h
    have hh : t.val * R = u.val * R := congrArg Fin.val h
    exact Fin.ext (Nat.eq_of_mul_eq_mul_right hr hh)
  simp only [tiles,card_image_of_injective _ hi,card_univ,Fintype.card_fin]

theorem tile_bound {R : ℕ} (hr : 0 < R) {t : Fin M} (ht : t ∈ tiles M R) :
    t.val + R ≤ M := by
  obtain ⟨j,_,rfl⟩ := mem_image.mp ht
  have h := (Nat.le_div_iff_mul_le hr).mp j.isLt
  rw [Nat.succ_mul] at h
  exact h

theorem tile_here {R : ℕ} (hr : 0 < R) {t i : Fin M} (ht : t ∈ tiles M R)
    (hu : (i-t).val < R) : i.val / R * R = t.val := by
  have hh := tile_bound hr ht
  have he := Fin.val_add_eq_of_add_lt (a:=t) (b:=i-t) (by omega)
  rw [add_sub_cancel] at he
  obtain ⟨j,_,rfl⟩ := mem_image.mp ht
  change i.val / R * R = j.val * R
  have hq : i.val / R = j.val := by
    change i.val = j.val * R + _ at he
    apply le_antisymm
    · apply Nat.le_of_lt_succ
      rw [Nat.div_lt_iff_lt_mul hr,Nat.succ_mul]
      omega
    · rw [Nat.le_div_iff_mul_le hr]
      omega
  rw [hq]

theorem tile_disjoint {R : ℕ} (hr : 0 < R) :
    ∀ t ∈ tiles M R, ∀ u ∈ tiles M R, t ≠ u → ∀ i,
      (∀ j, localTest R t i j = 1) ∨ (∀ j, localTest R u i j = 1) := by
  intro t ht u hu hne i
  by_cases h : (i-t).val < R
  · have h' : ¬(i-u).val < R := fun f =>
      hne <| Fin.ext ((tile_here hr ht h).symm.trans (tile_here hr hu f))
    right
    intro j
    exact ite_eq_right fun hc => h' hc.1
  · left
    intro j
    exact ite_eq_right fun hc => h hc.1

def tilt (q : Fin M → Fin M → ℝ) (R : ℕ) (a : ℝ) (i j : Fin M) :=
  q i j * exp (a*cost R j)

theorem penalty_sum {q : Fin M → Fin M → ℝ} (hq : ∀ i j, 0 ≤ q i j)
    (R : ℕ) {a : ℝ} (ha : 0 ≤ a) :
    ∑ s : Links M, (if cuts s = ∅ then ∏ i, q i (s i) else 0) ≤
      moment (tilt q R a) (localTest R) (tiles M R) (1-exp (-a)) := by
  apply sum_le_sum
  intro s _
  have h := mul_le_mul_of_nonneg_left (cover_penalty R s (tiles M R) ha)
    (prod_nonneg (s:=univ) (f:=fun i => q i (s i)) (fun i _ => hq i _))
  simp only [mul_ite,mul_one,mul_zero,← mul_assoc] at h
  unfold tilt
  rw [prod_mul_distrib]
  exact h

end IsingCyclic
#print axioms IsingCyclic.tiles_size
#print axioms IsingCyclic.tile_bound
#print axioms IsingCyclic.tile_here
#print axioms IsingCyclic.tile_disjoint
#print axioms IsingCyclic.penalty_sum
