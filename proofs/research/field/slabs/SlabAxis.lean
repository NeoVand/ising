import SlabMirror

/-! Slab estimates for the physical cubic lattice. -/
noncomputable section
namespace FieldParity.Local.Slabs
open IsingCover Finset Real Filter Topology IsingWind.Flat TilePressure
open scoped Classical
variable {κ h : ℝ}

theorem reflection (κ h : ℝ) (x : Cubic) :
    C h (cubicK κ) (reflect x) 0 = C h (cubicK κ) x 0 := by
  have he (D : Finset Cubic) :
      bulk h (cubicK κ) (D.map mir.toEmbedding) = bulk h (cubicK κ) D := by
    rw [←orient_bulk κ h D]
    unfold bulk
    have hm (Λ : Finset Cubic) :
        momentAt h (orient κ) D Λ =
          momentAt h (cubicK κ) (D.map mir.toEmbedding) (Λ.map mir.toEmbedding) := by
      unfold momentAt
      by_cases ha : D ⊆ Λ
      · rw [ite_eq_left ha,ite_eq_left (map_subset_map.mpr ha),← boxImage_sites]
        unfold boxNet
        rw [restrict_avg (boxImage mir.toEmbedding Λ) h (boxK (orient κ) Λ)
          (boxK (cubicK κ) (Λ.map mir.toEmbedding)) (fun u v => reflected κ u.val v.val),
          boxImage_links,all_on]
      rw [ite_eq_right ha,ite_eq_right (mt map_subset_map.mp ha)]
    simp_rw [hm]
    exact (show Function.Surjective (fun Λ : Finset Cubic => Λ.map mir.toEmbedding) from
      fun L => ⟨L.map mir.symm.toEmbedding,by ext; simp⟩).iSup_comp
      (momentAt h (cubicK κ) (D.map mir.toEmbedding)) |>.symm
  have hz : mir 0 = 0 := by change reflect 0 = 0; ext i; simp [reflect]
  have hm : pair (reflect x) 0 = (pair x 0).map mir.toEmbedding := by
    change pair (mir x) 0 = _
    by_cases hx : x = 0
    · simp [hx,hz,pair]
    have h : mir x ≠ 0 := fun he => hx (mir.injective (he.trans hz.symm))
    simp [pair,h,hx,hz]
  have hs : ({reflect x} : Finset Cubic) = ({x} : Finset Cubic).map mir.toEmbedding := by
    rw [map_singleton]
    rfl
  rw [C,C,hm,hs,he,he]

def axial (hk : 0 < κ) (hh : 0 ≤ h) := lengthRate hk hh (axis 0)

theorem axial_pos (hk : 0 < κ) (hh : 0 < h) : 0 < axial hk hh.le := by
  apply rate_strict hk hh.le hh
  intro he
  have := congrFun he 0
  simp [axis] at this

theorem axial_bound (hk : 0 < κ) (hh : 0 ≤ h) (x y : Cubic) (d : ℕ)
    (hd : x 0 = y 0 + (d:ℤ)) :
    C h (cubicK κ) x y ≤ exp (-axial hk hh * d) := by
  let z := x-y
  have he : z + reflect z = (2*d) • axis 0 := by
    ext i
    by_cases hi : i = 0
    · subst i
      simp [z,reflect,axis,hd]
      ring
    simp [axis,reflect,hi]
  have hb := (bulk_product hk.le hh z (reflect z)).trans (upper_from_rate hk hh _)
  rw [reflection,he,rate_scale] at hb
  have hs : C h (cubicK κ) x y = C h (cubicK κ) z 0 := by
    simpa [z] using bulk_displace κ h (x-y) y
  rw [hs]
  apply le_of_sq_le_sq _ (exp_pos _).le
  rw [sq,sq,←exp_add]
  apply hb.trans_eq
  congr 1
  unfold axial
  push_cast
  ring

end FieldParity.Local.Slabs
namespace FieldParity.Local
open IsingBand WindingBand TilePressure
theorem axial_projection {κ h : ℝ} (hk : 0 < κ) (hh : 0 ≤ h) (t : ℕ) (u : Offset) :
    corr κ h t u ≤ rate (lengthRate hk hh (axis 0)) t :=
  Slabs.axial_bound hk hh (point t u) 0 t (by simp [point])
end FieldParity.Local
#print axioms FieldParity.Local.Slabs.reflection
#print axioms FieldParity.Local.axial_projection
