import CubicTorus
/-! Lattice invariance of the physical rate, by reindexing the gas. -/
open IsingWind.Flat BulkBridge Spin Finset Filter
noncomputable section
namespace ShapeSymmetry

variable (M : Site ≃ Site) (hM : steps3.map M.toEmbedding = steps3)
  (hadd : ∀ i j, M (i+j) = M i + M j)
include hM hadd

theorem mirror_adj (i : Site) :
    cubic.adj (M i) = (cubic.adj i).map M.toEmbedding := by
  have hh := hM
  have hm : (Equiv.addLeft i).toEmbedding.trans M.toEmbedding =
      M.toEmbedding.trans (Equiv.addLeft (M i)).toEmbedding := by
    ext j : 1
    change M (i+j) = M i + M j
    exact hadd i j
  unfold cubic
  simp only [Finset.map_map, hm, ← Finset.map_map M.toEmbedding,hh]

theorem reflected_edges (A : Finset Site) :
    edges cubic (A.map M.toEmbedding) = edges cubic A := by
  unfold edges
  rw [sum_map]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  change #(cubic.adj (M i) ∩ _) = _
  rw [mirror_adj M hM hadd,← map_inter,card_map]

theorem reflected_hit (u z : ℝ) (A : Finset Site) :
    bulkHit cubic u z (A.map M.toEmbedding) = bulkHit cubic u z A := by
  let e := M.finsetCongr
  have he (B : Finset Site) : gas cubic u z (e B) = gas cubic u z B := by
    simp only [gas,e,Equiv.finsetCongr_apply,card_map,reflected_edges M hM hadd]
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
    bulkCov cubic u z (M i) (M j) = bulkCov cubic u z i j := by
  have h (a : Site) : bulkHit cubic u z {M a} = bulkHit cubic u z {a} := by
    simpa only [Finset.map_insert,Finset.map_singleton,Equiv.toEmbedding_apply] using reflected_hit M hM hadd u z {a}
  have h2 : bulkHit cubic u z {M i,M j} = bulkHit cubic u z {i,j} := by
    simpa only [Finset.map_insert,Finset.map_singleton,Equiv.toEmbedding_apply] using reflected_hit M hM hadd u z {i,j}
  rw [bulkCov,bulkCov,h,h,h2]


variable {p u z : ℝ} (hr : Regime p u z)
theorem map_rate {x y : Cubic} (he : M (atSite x) = atSite y) :
    (physical hr).ξ y = (physical hr).ξ x := by
  let f : Site →+ Site := AddMonoidHom.mk' M hadd
  apply tendsto_nhds_unique (norm_limit hr y)
  apply (norm_limit hr x).congr
  intro n
  have hk := reflected_cov M hM hadd u z 0 (atSite (n • x))
  change bulkCov cubic u z (f 0) (f (atSite (n • x))) = _ at hk
  rw [map_zero,map_nsmul,map_nsmul,show f (atSite x) = atSite y from he,← map_nsmul] at hk
  rw [half,half,half,hk,map_nsmul]

omit hM hadd
def swap12 : Site ≃ Site where
  toFun x := (x.2.1,x.1,x.2.2)
  invFun x := (x.2.1,x.1,x.2.2)
  left_inv _ := rfl
  right_inv _ := rfl
def swap13 : Site ≃ Site where
  toFun x := (x.2.2,x.2.1,x.1)
  invFun x := (x.2.2,x.2.1,x.1)
  left_inv _ := rfl
  right_inv _ := rfl
def flip3 : Site ≃ Site where
  toFun x := (x.1,x.2.1,-x.2.2)
  invFun x := (x.1,x.2.1,-x.2.2)
  left_inv _ := by simp
  right_inv _ := by simp

def ρ (a b c : ℤ) := (physical hr).ξ ![a,b,c]

theorem xy (a b c : ℤ) : ρ hr b a c = ρ hr a b c :=
  map_rate swap12 (by decide) (fun _ _ => rfl) hr rfl
theorem xz (a b c : ℤ) : ρ hr c b a = ρ hr a b c :=
  map_rate swap13 (by decide) (fun _ _ => rfl) hr rfl
theorem mirror (a b c : ℤ) : ρ hr a b (-c) = ρ hr a b c :=
  map_rate flip3 (by decide) (by intros; simp [flip3,add_comm]) hr rfl

theorem erase (a b c : ℤ) : ρ hr a b 0 ≤ ρ hr a b c := by
  have hh := norm_add hr ![a,b,c] ![a,b,-c]
  have he : (![a,b,c] : Cubic) + ![a,b,-c] = (2:ℕ) • (![a,b,0] : Cubic) := by
    ext i
    fin_cases i <;> simp [two_mul]
  rw [he,BulkBridge.norm_mul hr] at hh
  norm_num at hh
  have hh' : 2 * ρ hr a b 0 ≤ ρ hr a b c + ρ hr a b (-c) := hh
  rw [mirror] at hh'
  linarith

end ShapeSymmetry
#print axioms ShapeSymmetry.reflected_cov
#print axioms ShapeSymmetry.map_rate
#print axioms ShapeSymmetry.xy
#print axioms ShapeSymmetry.xz
#print axioms ShapeSymmetry.mirror
#print axioms ShapeSymmetry.erase
