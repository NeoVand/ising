import CubicTorus
/-! A tiled covering of an arbitrary quotient by cubes, cut at one wrap edge in each line. -/
open IsingCover IsingCover.Periodic IsingWind.Flat
noncomputable section
namespace TilePressure
abbrev Grid (n : ℕ) := Fin 3 → ZMod n
def axis (j : Fin 3) : Cubic := fun i => if i = j then 1 else 0
variable {n : ℕ} [NeZero n]

def place (a : Grid n) : Cubic := fun i => (a i).val

theorem place_mod (a : Grid n) : reduce n (place a) = a := by
  ext i
  simp [reduce,place]

theorem place_step (a : Grid n) (j : Fin 3) (ha : a j ≠ -1) :
    place (a + reduce n (axis j)) = place a + axis j := by
  have ht : (a j).val + 1 < n := by
    by_contra! he
    have hn : (a j).val + 1 = n := by have := (a j).val_lt; omega
    apply ha
    apply eq_neg_of_add_eq_zero_left
    have hz : ((↑((a j).val + 1)):ZMod n) = 0 := by rw [hn,ZMod.natCast_self]
    simpa using hz
  ext i
  by_cases hi : i = j
  · subst i
    have hf : ((1:ZMod n)).val = 1 := by
      have h : 1 < n := by omega
      simpa using ZMod.val_natCast_of_lt h
    have hm : ((a j)+(1:ZMod n)).val = (a j).val + 1 := by
      rw [ZMod.val_add_of_lt (by simpa [hf] using ht),hf]
    simp [place,reduce,axis,hm]
  simp [place,reduce,axis,hi]

def seam (k : ℝ) (a : Grid n) (j : Fin 3) : ℝ := if a j = -1 then 2*|k| else 0

theorem seam_one (k : ℝ) (j : Fin 3) :
    ∑ a : Grid n, seam k a j = Fintype.card (Grid n) * (2*|k|/(n:ℝ)) := by
  let d (u : ZMod n) : Grid n := fun i => if i = j then u else 0
  have hs (a : Grid n) : ∑ u : ZMod n, seam k (a + d u) j = 2*|k| := by
    have h (u : ZMod n) : a j + u = -1 ↔ u = -1 - a j := by rw [eq_sub_iff_add_eq,add_comm]
    simp [seam,d,h]
  have he (u : ZMod n) : ∑ a : Grid n, seam k (a + d u) j = ∑ a : Grid n, seam k a j :=
    Fintype.sum_equiv (Equiv.addRight (d u)) _ _ (fun _ => rfl)
  have ht : ∑ a : Grid n, ∑ u : ZMod n, seam k (a + d u) j =
      ∑ _ : ZMod n, ∑ a : Grid n, seam k a j := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun u _ => he u)
  simp only [hs,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,ZMod.card] at ht
  rw [← mul_div_assoc,eq_div_iff (Nat.cast_ne_zero.mpr (NeZero.ne n)),mul_comm]
  exact ht.symm

theorem seams (k : ℝ) :
    ∑ a : Grid n, ∑ j, seam k a j = Fintype.card (Grid n) * (6*|k|/(n:ℝ)) := by
  rw [Finset.sum_comm]
  simp only [seam_one,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  push_cast
  ring

variable {Γ : AddSubgroup Cubic} (hq : Γ ≤ (reduce n).ker)

abbrev down (hq : Γ ≤ (reduce n).ker) := QuotientAddGroup.lift Γ (reduce n) hq

def tiles (hq : Γ ≤ (reduce n).ker) :
    (down hq).ker × Grid n ≃ (Cubic ⧸ Γ) where
  toFun b := b.1.val + proj Γ (place b.2)
  invFun w := (⟨w - proj Γ (place (down hq w)), by
    rw [AddMonoidHom.mem_ker,map_sub]
    change down hq w - reduce n (place (down hq w)) = 0
    rw [place_mod,sub_self]⟩,down hq w)
  left_inv b := by
    have he : down hq (b.1.val + proj Γ (place b.2)) = b.2 := by
      rw [map_add,AddMonoidHom.mem_ker.mp b.1.2,zero_add]
      exact place_mod b.2
    apply Prod.ext
    · apply Subtype.ext
      dsimp only
      rw [he,add_sub_cancel_right]
    exact he
  right_inv w := sub_add_cancel _ _

theorem tile_neighbor (b : (down hq).ker) (a : Grid n) (j : Fin 3) (ha : a j ≠ -1) :
    tiles hq (b,a + reduce n (axis j)) = tiles hq (b,a) + proj Γ (axis j) := by
  change b.val + proj Γ (place (a + reduce n (axis j))) = b.val + proj Γ (place a) + _
  rw [place_step a j ha,map_add,add_assoc]

end TilePressure
#print axioms TilePressure.place_mod
#print axioms TilePressure.place_step
#print axioms TilePressure.seam_one
#print axioms TilePressure.seams
#print axioms TilePressure.tiles
#print axioms TilePressure.tile_neighbor
