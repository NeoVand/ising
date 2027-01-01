import SlabSeam
import SlabPiece

/-! Slab estimates for the physical cubic lattice. -/
noncomputable section
namespace FieldParity.Local.Slabs
open IsingCover Finset Real Filter Topology IsingWind.Flat TilePressure
open scoped Classical
variable {κ h : ℝ}

def profile (h : ℝ) (D : Finset Cubic) (s : ℤ) := ∑ v ∈ D, K h s (v 0)

theorem profile_mono (h : ℝ) {A B : Finset Cubic} (ha : A ⊆ B) (s : ℤ) :
    profile h A s ≤ profile h B s :=
  sum_le_sum_of_subset_of_nonneg ha (fun _ _ _ => (Kpos ..).le)

theorem profile_control (κ h : ℝ) (D Λ : Finset Cubic) (s : ℤ) :
    chargeAt (boxNet h (cubicK κ) Λ) (fun v => v.val 0) (D.subtype (· ∈ Λ)) h s ≤
      6 * profile h D s := by
  apply (charge (cube_degree κ h Λ) (D.subtype (· ∈ Λ))
    (fun v => K h s (v.val 0)) (fun _ => (Kpos ..).le)).trans
  norm_num only [Nat.cast_ofNat]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  let T := D.subtype (· ∈ Λ)
  have hi : Set.InjOn (@Subtype.val Cubic (· ∈ Λ)) (T:Set Λ) :=
    fun _ _ _ _ hv => Subtype.ext hv
  refine le_trans (le_of_eq (sum_image (f:=fun v : Cubic => K h s (v 0)) hi).symm) ?_
  exact profile_mono h (fun v hv => by
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hv
    exact mem_subtype.mp ha) s

theorem split_tau (hk : 0 ≤ κ) (hh : 0 ≤ h) {A B : Finset Cubic} {s : ℤ} {L : ℝ}
    (ha : ∀ v ∈ A, v 0 ≤ s) (hb : ∀ v ∈ B, s < v 0)
    (hl : profile h (A ∪ B) s ≤ L) :
    tau κ h (A ∪ B) ≤ tau κ h A * tau κ h B * exp (loss κ h (6*L)) := by
  apply le_of_tendsto_of_tendsto (tau_tendsto hk hh _)
    (((tau_tendsto hk hh _).mul (tau_tendsto hk hh _)).mul_const _)
  filter_upwards with Λ
  let G := boxNet h (cubicK κ) Λ
  have hk' (e) : G.K e ≤ κ := by
    change cubicK κ e.1.val e.2.val ≤ κ
    unfold cubicK
    split <;> first | exact hk | exact le_rfl
  have h₀ (D) (hd : D ⊆ A ∪ B) := (profile_control κ h D Λ s).trans
    (mul_le_mul_of_nonneg_left ((profile_mono h hd s).trans hl) (by norm_num))
  have he : (A ∪ B).subtype (· ∈ Λ) = A.subtype (· ∈ Λ) ∪ B.subtype (· ∈ Λ) := by
    ext; simp
  simp only [tauAt,he]
  exact seam G (fun _ => cubic_pos hk _ _) hk' hk hh (fun _ => le_rfl)
    (cube_height _ _ _) (fun v hv => ha _ (mem_subtype.mp hv))
    (fun v hv => hb _ (mem_subtype.mp hv)) (h₀ _ subset_union_left) (h₀ _ subset_union_right)

theorem empty_tau (hk : 0 ≤ κ) (hh : 0 ≤ h) : tau κ h ∅ = 1 := by
  apply tendsto_nhds_unique (tau_tendsto hk hh ∅)
  refine tendsto_const_nhds.congr' (Eventually.of_forall (fun Λ => ?_))
  rw [tauAt,ConeMass.tau,←ConeMass.cut_eq]
  have he : ConeMass.cutGraph (boxNet h (cubicK κ) Λ)
      ((∅:Finset Cubic).subtype (· ∈ Λ)) = boxNet h (cubicK κ) Λ := by
    simp [ConeMass.cutGraph,ConeMass.masked]
  rw [he,div_self (Graph.Z_pos _).ne']

end FieldParity.Local.Slabs
#print axioms FieldParity.Local.Slabs.split_tau
#print axioms FieldParity.Local.Slabs.empty_tau
