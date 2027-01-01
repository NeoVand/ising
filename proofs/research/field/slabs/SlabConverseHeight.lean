import SlabConversePatch

/-! Intrinsic height with no seam ambiguity and a uniform bound on pair moments. -/
noncomputable section
namespace FieldParity.Local.Zero
open Finset IsingCover Real Filter Topology IsingWind.Flat TilePressure
open FieldGlue.Box
open scoped Classical
variable {κ c : ℝ} {V E : Type} [DecidableEq V] [Fintype V] {G : Graph V E}

omit [DecidableEq V] in
theorem World.radial_height (P : World G κ) {R : ℕ} (hc : P.clear R)
    {o y : V} {x : Cubic} (hx : x ∈ cube R) (hy : P.go o y x) :
    ∃ p : V → ℤ, Height G p ∧ p o + (radius x).toNat ≤ p y := by
  have hex (v : V) : ∃ d, v ∈ P.balls d o ∨ R ≤ d := ⟨R,Or.inr le_rfl⟩
  let d := fun v => Nat.find (hex v)
  have hu (v : V) : d v ≤ R := Nat.find_min' (hex v) (Or.inr le_rfl)
  have ho : d o ≤ 0 := Nat.find_min' (hex o) (Or.inl ((P.growth.chart 0).self _))
  have hb (v w : V) (hl : Link G v w) : d w ≤ d v + 1 := by
    apply Nat.find_min' (hex w)
    rcases Nat.find_spec (hex v) with hv|hv
    · exact Or.inl ((P.growth.chart (d v)).step o v w hv hl).1
    exact Or.inr (hv.trans (Nat.le_succ _))
  have hrad : (radius x).toNat ≤ d y := by
    rcases Nat.find_spec (hex y) with hm|hm
    · obtain ⟨u,hu',he⟩ := P.inside.mp hm
      have h := hc hx (World.sub (hu y) hu') hy he
      subst u
      exact Int.toNat_le.mpr ((cube_mem _ _).mp hu')
    exact (Int.toNat_le.mpr ((cube_mem _ _).mp hx)).trans hm
  refine ⟨fun v => (d v:ℤ),?_,by dsimp only; omega⟩
  intro e he
  have hl : Link G (G.src e) (G.dst e) := ⟨_,he,Or.inl ⟨rfl,rfl⟩⟩
  dsimp only
  exact ⟨by exact_mod_cast hb _ _ (link_rev G hl),by exact_mod_cast hb _ _ hl⟩

variable [Fintype E] [DecidableEq E]

theorem Control.direct (H : Control G c) (hk : ∀ e, 0 ≤ G.K e)
    (hh : ∀ v, G.h v = 0) {x y : V} {d : ℕ}
    (hd : ∃ p : V → ℤ, Height G p ∧ p x + d ≤ p y) :
    avg G (pair x y) ≤ exp (1 - c*(d+1)) := by
  have h₀ (v) : 0 ≤ G.h v := (hh v).ge
  have hs : avg G {x} = 0 := le_antisymm
    (by simpa using wick G hk hh (mem_singleton_self x)) (gks₁ G hk h₀ _)
  have ha : Apart G {y} {x} d := by simpa [Apart] using hd
  have he : spinJoint G {y} {x} = spinSum G (pair x y) := by
    apply sum_congr rfl
    intro s _
    rw [Suscept.pair_eval]
    simp only [monomial,prod_singleton]
    ring
  have hu := H.mixing hk h₀ ha
  rw [cov,hs,mul_zero,sub_zero,he,card_singleton,Nat.cast_one,one_mul] at hu
  exact hu

end FieldParity.Local.Zero
#print axioms FieldParity.Local.Zero.World.radial_height
#print axioms FieldParity.Local.Zero.Control.direct

