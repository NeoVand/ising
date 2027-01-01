import MassTriangle
import Mathlib.Analysis.Subadditive
open Finset Filter Real
noncomputable section
namespace Spin

/-! # The actual infinite cubic lattice and axial concatenation -/

abbrev Site := ℤ × ℤ × ℤ
def axis (n : ℕ) : Site := (n,0,0)
def steps3 : Finset Site := {(1,0,0),(-1,0,0),(0,1,0),(0,-1,0),(0,0,1),(0,0,-1)}

def cubic : Net Site where
  adj i := steps3.map (Equiv.addLeft i).toEmbedding
  loop := by
    intro i
    simp [steps3]
  degree := by intro i; rw [card_map]; decide
  symm := by
    intro i j
    have h (a b : Site) :
        a ∈ steps3.map (Equiv.addLeft b).toEmbedding ↔ a-b ∈ steps3 := by
      simp [mem_map_equiv,sub_eq_add_neg,add_comm]
    rw [h,h, ← neg_sub i j]
    generalize i-j = x
    simp only [steps3,mem_insert,mem_singleton,neg_eq_iff_eq_neg]
    simp only [Prod.neg_mk,neg_zero,neg_neg]
    tauto

theorem cubic_shift (x i : Site) :
    cubic.adj (x+i) = (cubic.adj i).map (Equiv.addLeft x).toEmbedding := by
  unfold cubic
  simp only [Finset.map_map]
  congr 1
  ext a : 1
  exact add_assoc x i a

theorem cubic_edge_shift (x : Site) (A : Finset Site) :
    edges cubic (A.map (Equiv.addLeft x).toEmbedding) = edges cubic A := by
  unfold edges
  rw [sum_map]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  change #(cubic.adj (x+i) ∩ _) = _
  rw [cubic_shift,← map_inter,card_map]

theorem cubic_hit_shift (u z : ℝ) (x : Site) (A : Finset Site) :
    bulkHit cubic u z (A.map (Equiv.addLeft x).toEmbedding) = bulkHit cubic u z A := by
  let e := (Equiv.addLeft x).finsetCongr
  have he (B : Finset Site) : gas cubic u z (e B) = gas cubic u z B := by
    simp only [gas,e,Equiv.finsetCongr_apply,card_map,cubic_edge_shift]
  have hh (B : Finset Site) : hit (e A) (e B) = hit A B := by
    simp [hit,e]
  have hs (s : Finset Site) : mean (e s) (gas cubic u z) (hit (e A)) =
      mean s (gas cubic u z) (hit A) := by
    have ht (B) : B ∈ s.powerset ↔ e B ∈ (e s).powerset := by simp [e]
    symm
    unfold mean raw
    congr 1
    · exact sum_equiv e ht fun B _ => by rw [he,hh]
    · exact sum_equiv e ht fun B _ => (he B).symm
  change bulkHit cubic u z (e A) = _
  unfold bulkHit
  rw [← e.surjective.iSup_comp (fun s => mean s (gas cubic u z) (hit (e A)))]
  simp_rw [hs]

theorem cubic_cov_shift (u z : ℝ) (x i j : Site) :
    bulkCov cubic u z (x+i) (x+j) = bulkCov cubic u z i j := by
  have h (a : Site) : bulkHit cubic u z {x+a} = bulkHit cubic u z {a} := by
    simpa using cubic_hit_shift u z x {a}
  have h2 : bulkHit cubic u z {x+i,x+j} = bulkHit cubic u z {i,j} := by
    simpa using cubic_hit_shift u z x {i,j}
  rw [bulkCov,bulkCov,h,h,h2]

def axial (u z : ℝ) (k : ℕ) := bulkRho cubic u z (axis 0) (axis k)

theorem axis_step (i : ℕ) : axis i ∈ cubic.adj (axis (i+1)) := by
  exact mem_map.mpr ⟨(-1,0,0),by simp [steps3],by
    change axis (i+1) + (-1,0,0) = _
    simp [axis,Prod.mk_add_mk]⟩

variable {p u z : ℝ}

theorem axial_lower (hr : Regime p u z) (n : ℕ) : (lead p u z/2)^n ≤ axial u z n :=
  bulk_path cubic hr axis axis_step (fun k => by simp [axis]; omega) n

theorem axial_pos (hr : Regime p u z) (n : ℕ) : 0 < axial u z n := by
  have hh : 0 < lead p u z := lt_of_le_of_lt (by unfold err; positivity) hr.strict
  exact lt_of_lt_of_le (by positivity) (axial_lower hr n)

theorem axial_concat (hr : Regime p u z) (k l : ℕ) :
    axial u z k * axial u z l ≤ axial u z (k+l) := by
  have he (m : ℕ) : axis k + axis m = axis (k+m) := by simp [axis,Prod.mk_add_mk]
  have h := bulk_triangle cubic hr.interaction.le hr.occupied (axis 0) (axis k) (axis (k+l))
  have h1 := cubic_cov_shift u z (axis k) (axis 0) (axis l)
  have h2 := cubic_cov_shift u z (axis k) (axis 0) (axis 0)
  simp only [he, Nat.add_zero] at h1 h2
  rw [h1,h2] at h
  unfold axial bulkRho
  have hz' := bulk_cov_pos cubic hr.interaction.le hr.occupied (axis 0)
  rw [div_mul_div_comm,div_le_div_iff₀ (by positivity) hz']
  exact le_trans (mul_le_mul_of_nonneg_right h hz'.le) (by exact le_of_eq (by ring))

theorem axial_subadditive (hr : Regime p u z) :
    Subadditive (fun k => -log (axial u z k)) := by
  intro k l
  have h := log_le_log (mul_pos (axial_pos hr k) (axial_pos hr l)) (axial_concat hr k l)
  rw [log_mul (axial_pos hr k).ne' (axial_pos hr l).ne'] at h
  linarith

end Spin

#print axioms Spin.cubic_shift
#print axioms Spin.cubic_edge_shift
#print axioms Spin.cubic_hit_shift
#print axioms Spin.cubic_cov_shift
#print axioms Spin.axis_step
#print axioms Spin.axial_lower
#print axioms Spin.axial_pos
#print axioms Spin.axial_concat
#print axioms Spin.axial_subadditive
