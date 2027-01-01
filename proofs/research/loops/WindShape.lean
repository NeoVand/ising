import WindCubic

/-!
# Cubic pressure theorem using fixed, unscaled lattice data

The base, intermediate and doubled lattices are fixed subgroups of ℤ³.
Scaling, character transfer, the volume, and the dyadic closure are
deduced inside the proof.
-/

open IsingCover.Periodic IsingCost Filter
open scoped Classical Topology
noncomputable section
namespace IsingWind.Flat

variable {J : Type*} [Fintype J] {C : Bulk Cubic} {d : J → Cubic}
  {K : J → ℝ} {h : ℝ} {v w : Cubic}

inductive Refinement (C : Bulk Cubic) (d : J → Cubic) (K : J → ℝ) (h : ℝ)
    (Δ Δ' : AddSubgroup Cubic) [∀ n, Fintype (Cubic ⧸ family Δ n)]
    [∀ n, DecidableEq (Cubic ⧸ family Δ n)] (v : Cubic) : Prop where
  | mk {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] {Λ : AddSubgroup A}
      [IsClosed (Λ : Set A)] [CompactSpace (A ⧸ Λ)]
      (F : Embedding Δ Λ) (X : Cell Λ) (c : Character Λ)
      (metric : ∀ x, C.ξ x = ‖F.φ x‖)
      (spin : LocalSpin (mesh F X c d) K h C)
      (member : v ∈ Δ) (odd : c.bit (F.φ v) = true)
      (minimum : ∀ u ∈ Δ, c.bit (F.φ u) = true → C.ξ v ≤ C.ξ u)
      (kernel : next F c = Δ') : Refinement C d K h Δ Δ' v

variable {Δ Δ' : AddSubgroup Cubic} [Δ.FiniteIndex]
  [∀ n, Fintype (Cubic ⧸ family Δ n)] [∀ n, DecidableEq (Cubic ⧸ family Δ n)]

theorem Refinement.toStage (p : Refinement C d K h Δ Δ' v) :
    Stage.{_,_,0,0,0} C d K h (family Δ) (family Δ') v := by
  cases p with
  | mk F X c he hi hw ho hm hk =>
    rw [← hk]
    exact cubic_stage F X c he hi hw ho hm

theorem Refinement.doubled (p : Refinement C d K h Δ (Δ'.map (times Cubic 2)) v) :
    Stage.{_,_,0,0,0} C d K h (family Δ) (fun n => family Δ' (2*n)) v := by
  cases p.toStage with
  | mk M c P V hs hi hc hm ho hk hp =>
    refine .mk M c P V hs hi hc hm ho ?_ hp
    filter_upwards [hk,double_family Δ'] with n hn he
    exact hn.trans he

variable {Δ₁ Δ₂ : AddSubgroup Cubic} [Δ₁.FiniteIndex] [Δ₂.FiniteIndex]
  [∀ n, Fintype (Cubic ⧸ family Δ₁ n)] [∀ n, DecidableEq (Cubic ⧸ family Δ₁ n)]
  [∀ n, Fintype (Cubic ⧸ family Δ₂ n)] [∀ n, DecidableEq (Cubic ⧸ family Δ₂ n)]
  {v₁ v₂ : Cubic} {P : ℝ}

theorem cubic_shape [DecidableEq J]
    (p : Refinement C d K h Δ Δ₁ v)
    (p₁ : Refinement C d K h Δ₁ Δ₂ v₁)
    (p₂ : Refinement C d K h Δ₂ (Δ.map (times Cubic 2)) v₂)
    (hw : w ∈ Δ) (hn : w ≠ 0)
    (hmin : ∀ x ∈ Δ, x ≠ 0 → C.ξ w ≤ C.ξ x)
    (hl : Tendsto (fun n => pressure (family Δ n) d K h) atTop (𝓝 P)) :
    Tendsto (fun n : ℕ => -Real.log (pressure (family Δ n) d K h - P) / n)
      atTop (𝓝 (C.ξ w)) := by
  have hp : 0 < C.ξ w := by
    cases p with
    | mk F X c he _ _ _ _ _ =>
      rw [he]
      exact norm_pos_iff.mpr (fun h => hn (F.inj (h.trans F.φ.map_zero.symm)))
  exact shape p.toStage p₁.toStage p₂.doubled (dilates Δ) cubic_free hw hp hn hmin hl

end IsingWind.Flat

#print axioms IsingWind.Flat.Refinement.toStage
#print axioms IsingWind.Flat.Refinement.doubled
#print axioms IsingWind.Flat.cubic_shape
