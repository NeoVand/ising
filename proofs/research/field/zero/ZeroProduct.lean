import ZeroDomination
noncomputable section
namespace FieldParity.Local.Zero
open Finset IsingCover Real Filter Topology IsingWind.Flat
open scoped Classical
variable {V E : Type} [DecidableEq V]

variable [Fintype V] [Fintype E] (G : Graph V E)

theorem isolated_Z : (onSet G ∅).Z = ∏ v, 2*cosh (G.h v) := by
  have he (h : ℝ) : (∑ i : Bool, field h i) = 2*cosh h := by
    simp [field,spin,cosh_eq]
    ring
  have ha : (onSet G ∅).Z = ∑ s : Spin V, ∏ v, field (G.h v) (s v) := by
    simp [Graph.Z,Graph.weight,onSet,interaction]
  rw [ha,← Fintype.prod_sum (fun w i => field (G.h w) i)]
  simp_rw [he]

theorem independent_ratio (hk : ∀ e, 0 ≤ G.K e) (hh : ∀ v, 0 ≤ G.h v)
    (h : V → ℝ) (hu : ∀ v, G.h v ≤ h v) :
    G.Z ≤ (∏ v, cosh (G.h v)/cosh (h v)) * (profile G h).Z := by
  let d := fun v => h v - G.h v
  have he := normalized_field G (onSet G ∅) (onK G hk _) hh (monotone G hk hh ∅)
    d d (fun v => sub_nonneg.mpr (hu v)) (fun _ => le_rfl) univ ∅
  have hz (F : Graph V E) : spinSum F ∅ = F.Z := by simp [spinSum,monomial,Graph.Z]
  have h₁ : raised (onSet G ∅) d univ = onSet (profile G h) ∅ :=
    profile_eq (onSet G ∅) h
  rw [hz,hz,h₁,show raised G d univ = profile G h from profile_eq G h,
    div_le_div_iff₀ (onSet G ∅).Z_pos G.Z_pos,isolated_Z,isolated_Z] at he
  have h₂ : (∏ v, cosh (G.h v)/cosh (h v)) =
      (∏ v, 2*cosh (G.h v)) / (∏ v, 2*cosh (h v)) := by
    rw [← prod_div_distrib]
    exact prod_congr rfl fun _ _ => (mul_div_mul_left _ _ (by norm_num : (2:ℝ) ≠ 0)).symm
  have hp : 0 < ∏ v, 2*cosh (h v) := prod_pos (fun _ _ => mul_pos (by norm_num) (cosh_pos _))
  rw [h₂,div_mul_eq_mul_div,le_div_iff₀ hp,mul_comm,mul_comm _ (profile G h).Z]
  exact he

end FieldParity.Local.Zero
#print axioms FieldParity.Local.Zero.isolated_Z
#print axioms FieldParity.Local.Zero.independent_ratio
