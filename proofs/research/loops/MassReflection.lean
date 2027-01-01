import MassAxial
open Finset Filter Real
noncomputable section
namespace Spin

def sideMirror : Site ≃ Site where
  toFun x := (x.1,-x.2.1,-x.2.2)
  invFun x := (x.1,-x.2.1,-x.2.2)
  left_inv x := by simp
  right_inv x := by simp

theorem mirror_adj (i : Site) :
    cubic.adj (sideMirror i) = (cubic.adj i).map sideMirror.toEmbedding := by
  have hh : steps3.map sideMirror.toEmbedding = steps3 := by decide
  have hm : (Equiv.addLeft i).toEmbedding.trans sideMirror.toEmbedding =
      sideMirror.toEmbedding.trans (Equiv.addLeft (sideMirror i)).toEmbedding := by
    ext j : 1
    change sideMirror (i+j) = sideMirror i + sideMirror j
    simp [sideMirror,add_comm]
  unfold cubic
  simp only [Finset.map_map, hm, ← Finset.map_map sideMirror.toEmbedding,hh]

theorem reflected_edges (A : Finset Site) :
    edges cubic (A.map sideMirror.toEmbedding) = edges cubic A := by
  unfold edges
  rw [sum_map]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  change #(cubic.adj (sideMirror i) ∩ _) = _
  rw [mirror_adj,← map_inter,card_map]

theorem reflected_hit (u z : ℝ) (A : Finset Site) :
    bulkHit cubic u z (A.map sideMirror.toEmbedding) = bulkHit cubic u z A := by
  let e := sideMirror.finsetCongr
  have he (B : Finset Site) : gas cubic u z (e B) = gas cubic u z B := by
    simp only [gas,e,Equiv.finsetCongr_apply,card_map,reflected_edges]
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

theorem reflected_cov (u z : ℝ) (i j : Site) :
    bulkCov cubic u z (sideMirror i) (sideMirror j) = bulkCov cubic u z i j := by
  have h (a : Site) : bulkHit cubic u z {sideMirror a} = bulkHit cubic u z {a} := by
    simpa only [Finset.map_insert,Finset.map_singleton,Equiv.toEmbedding_apply] using reflected_hit u z {a}
  have h2 : bulkHit cubic u z {sideMirror i,sideMirror j} = bulkHit cubic u z {i,j} := by
    simpa only [Finset.map_insert,Finset.map_singleton,Equiv.toEmbedding_apply] using reflected_hit u z {i,j}
  rw [bulkCov,bulkCov,h,h,h2]


variable {p u z : ℝ}

theorem reflect_square (hu : 0 ≤ u) (hz : 0 < z) (k : ℕ) (d : ℤ × ℤ) :
    (bulkRho cubic u z (axis 0) (k,d))^2 ≤ axial u z (2*k) := by
  let X : Site := (k,d)
  let mX := sideMirror X
  let o := axis 0
  have h0 : X + o = X := by simp [o,axis,X,Prod.mk_add_mk]
  have h1 : X + mX = axis (2*k) := by
    rcases d with ⟨a,b⟩
    simp [mX,X,sideMirror,axis,Prod.mk_add_mk,two_mul]
  have h2 := cubic_cov_shift u z X o mX
  rw [h0,h1] at h2
  have h3 := reflected_cov u z o X
  rw [show sideMirror o = o by simp [o,axis,sideMirror]] at h3
  have h4 := cubic_cov_shift u z X o o
  rw [h0] at h4
  have hh := bulk_triangle cubic hu hz o X (axis (2*k))
  rw [h4,h2,show bulkCov cubic u z o mX = _ from h3] at hh
  have hd := bulk_cov_pos cubic hu hz o
  change (bulkCov cubic u z o X / bulkCov cubic u z o o)^2 ≤
    bulkCov cubic u z o (axis (2*k)) / bulkCov cubic u z o o
  rw [pow_two,div_mul_div_comm,div_le_div_iff₀ (by positivity) hd]
  exact (mul_le_mul_of_nonneg_right hh hd.le).trans_eq (by ring)

theorem reflected_envelope (hr : Regime p u z) (k : ℕ) (d : ℤ × ℤ) :
    |bulkRho cubic u z (axis 0) (k,d)| ≤ exp (-axialMass u z * k) := by
  apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (by positivity)
  rw [sq_abs,← exp_nat_mul]
  refine (reflect_square hr.interaction.le hr.occupied k d).trans
    ((axial_envelope hr _).trans_eq ?_)
  push_cast
  congr 1
  ring

end Spin

#print axioms Spin.mirror_adj
#print axioms Spin.reflected_edges
#print axioms Spin.reflected_hit
#print axioms Spin.reflected_cov
#print axioms Spin.reflect_square
#print axioms Spin.reflected_envelope
