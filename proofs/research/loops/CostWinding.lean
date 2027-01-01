import CostTube

/-!
# Winding upper bounds on periodic Ising graphs

The selected support is a set of vertices of a periodic lattice graph.
The graph is embedded in a fixed flat torus and its steps tend to zero.
All probabilities refer to the actual finite replica sums. Analytic
inputs remain explicit and concern only local, separated tests.
-/

open IsingCover IsingCover.Periodic Metric Filter TopologicalSpace IsingTower
open scoped Classical
noncomputable section
namespace IsingCost.Deck

variable {A B T J H : Type*} [NormedAddCommGroup A] [AddCommGroup B] [MetricSpace T]
  [AddCommGroup H] {Λ : AddSubgroup A} {Γ : AddSubgroup B} {D : Deck Λ T H}
  {ι : B →+ A} {d : J → B} {σ : Mask ((B ⧸ Γ) × J)} {P : Λ → Prop}

theorem project_link (K : J → ℝ) (h : ℝ) {x y : B} (q : Steps Γ d σ x y) :
    (lattice Γ d K h).Linked σ (proj Γ x) (proj Γ y) := by
  induction q with
  | nil => exact ⟨_,.nil _⟩
  | edge x i he =>
    rw [map_add]
    exact ⟨_,.edge (proj Γ x,i) he⟩
  | rev _ ih =>
    obtain ⟨_,p⟩ := ih
    exact ⟨_,p.rev⟩
  | join _ _ ih ij =>
    obtain ⟨_,p⟩ := ih
    obtain ⟨_,q⟩ := ij
    exact ⟨_,p.join q⟩

/-- The sheet label stays constant along any path whose reachable
component is confined to the chosen patch. -/
theorem stay {K : J → ℝ} {h : ℝ} {x y : B} (q : Steps Γ d σ x y)
    (R : B → Prop) (u : B ⧸ Γ)
    (he : ∀ x i, σ (proj Γ x,i) = true →
      (lattice Γ d K h).Linked σ u (proj Γ x) → (R x ↔ R (x+d i)))
    (hx : (lattice Γ d K h).Linked σ u (proj Γ x)) : R x ↔ R y := by
  induction q with
  | nil => exact Iff.rfl
  | edge x i hp => exact he _ _ hp hx
  | rev p ih =>
    obtain ⟨a,hx⟩ := hx
    obtain ⟨b,hp⟩ := project_link K h p
    exact (ih ⟨_,hx.join hp.rev⟩).symm
  | join p _ ih ij =>
    obtain ⟨a,hx⟩ := hx
    obtain ⟨b,hp⟩ := project_link K h p
    exact (ih ⟨a,hx⟩).trans (ij ⟨_,hx.join hp⟩)

/-- A nonzero lifted displacement forces a macroscopic arm, from
any given starting vertex of that closed walk. -/
theorem long_arm (K : J → ℝ) (h : ℝ) {z : B ⧸ Γ → T}
    (hz : ∀ x, z (proj Γ x) = D.Q.π (ι x)) (hm : ∀ i, ‖ι (d i)‖ ≤ D.m/4)
    {x y : B} (q : Steps Γ d σ x y) {t : Λ} (ht : t ≠ 0) (ht' : ι y = ι x+t) :
    ∃ v, D.m/4 ≤ dist (z (proj Γ x)) (z v) ∧ (lattice Γ d K h).Linked σ (proj Γ x) v := by
  by_contra! hn
  have hp := D.pos
  have hi (b : B) (hb : (lattice Γ d K h).Linked σ (proj Γ x) (proj Γ b)) :
      InSheet Λ {ι x} (D.m/4) (ι b) := by
    apply D.in_sheet
    apply mem_thickening_iff.mpr
    refine ⟨_,⟨ι x,rfl,rfl⟩,?_⟩
    rw [← hz,← hz,dist_comm]
    exact lt_of_not_ge (fun he => hn _ he hb)
  have hs : Sheets Λ {ι x} (D.m/4) := by
    rintro u (rfl : u = ι x) v (rfl : v = ι x) l hl
    simp only [sub_self,zero_sub,norm_neg] at hl
    by_contra hne
    linarith [D.systole l hne]
  let R := fun b => CloseTo {ι x} (D.m/4) (ι b)
  have he (b : B) (i : J) (he : σ (proj Γ b,i) = true)
      (hb : (lattice Γ d K h).Linked σ (proj Γ x) (proj Γ b)) : R b ↔ R (b+d i) := by
    have hb' : (lattice Γ d K h).Linked σ (proj Γ x) (proj Γ (b+d i)) := by
      obtain ⟨_,p⟩ := hb
      rw [map_add]
      exact ⟨_,p.join (.edge (proj Γ b,i) he)⟩
    obtain ⟨l,hl⟩ := hi _ hb
    obtain ⟨u,hu⟩ := hi _ hb'
    have heq := hs.unique hl hu (by simpa [map_add] using hm i)
    subst u
    have h₀ : (R b ↔ l = 0) ∧ (R (b+d i) ↔ l = 0) := by
      constructor
      · constructor
        · intro hr
          exact hs.unique hl (by simpa using (show CloseTo {ι x} (D.m/4) (ι b) from hr) :
            CloseTo {ι x} (D.m/4) (ι b-(↑(0:Λ):A))) (by simp; positivity)
        · intro he
          simpa [R,he] using hl
      · constructor
        · intro hr
          exact hs.unique hu (by simpa using (show CloseTo {ι x} (D.m/4) (ι (b+d i)) from hr) :
            CloseTo {ι x} (D.m/4) (ι (b+d i)-(↑(0:Λ):A))) (by simp; positivity)
        · intro he
          simpa [R,he] using hu
    exact h₀.1.trans h₀.2.symm
  obtain ⟨_,(rfl : _ = ι x),he'⟩ := (stay q R (proj Γ x) he ⟨_,.nil _⟩).mp
    (show R x from ⟨_,rfl,by simp; positivity⟩)
  rw [ht',add_sub_cancel_left] at he'
  linarith [D.systole t ht]

/-- The marked subfamily has a prescribed total residue. Other open
paths in the same selected support are allowed. -/
inductive Marked (D : Deck Λ T H) (ι : B →+ A) (S : Set T)
    (d : J → B) (σ : Mask ((B ⧸ Γ) × J)) : Λ → Prop where
  | single (x y : B) (p : Steps Γ d σ x y) (hx : D.Q.π (ι x) ∈ S)
      (t : Λ) (he : ι y = ι x + t) : Marked D ι S d σ t
  | join {t u : Λ} : Marked D ι S d σ t → Marked D ι S d σ u → Marked D ι S d σ (t+u)

def Selected (D : Deck Λ T H) (ι : B →+ A) (d : J → B) (P : Λ → Prop)
    (ω : Mask ((B ⧸ Γ) × J)) (R : NonemptyCompacts T) :=
  ∃ σ ≤ ω, ∃ t : Λ, D.Marked ι R d σ t ∧ D.χ t ≠ 0 ∧ (∀ u, D.χ u = D.χ t → P u) ∧
    (∀ x i, σ (proj Γ x,i) = true → D.Q.π (ι x) ∈ R ∧ D.Q.π (ι (x+d i)) ∈ R) ∧
    ∀ p ∈ R, ∃ x y : B, ∃ l : Λ, l ≠ 0 ∧ D.Q.π (ι x) = p ∧
      Steps Γ d σ x y ∧ ι y = ι x+l

theorem Selected.observed (K : J → ℝ) (h : ℝ) {z : B ⧸ Γ → T}
    (hz : ∀ x, z (proj Γ x) = D.Q.π (ι x)) (hm : ∀ i, ‖ι (d i)‖ ≤ D.m/4)
    {R : NonemptyCompacts T} {ω : Mask ((B ⧸ Γ) × J)} (hr : D.Selected ι d P ω R) :
    Observed (lattice Γ d K h) z (D.m/4) ω R := by
  obtain ⟨σ,hs,_,_,_,_,he,ha⟩ := hr
  refine ⟨σ,hs,?_,?_⟩
  · rintro ⟨v,i⟩ hv
    have hvi := he (rep Γ v) i (by rwa [proj_rep])
    rw [← hz,← hz,map_add,proj_rep] at hvi
    exact hvi
  intro p hp
  obtain ⟨x,y,l,hl,hx,hq,hy⟩ := ha p hp
  obtain ⟨v,hv,hp⟩ := long_arm K h hz hm hq hl hy
  exact ⟨_,_,(hz x).trans hx,hv,hp⟩

theorem Selected.near {R S : NonemptyCompacts T} {ε : ℝ} (hd : dist R S < ε)
    {ω : Mask ((B ⧸ Γ) × J)} (hr : D.Selected ι d P ω R) :
    ∃ σ : Mask ((B ⧸ Γ) × J), ∃ t : Λ, D.Walks ι S ε d σ t ∧ D.χ t ≠ 0 ∧
    (∀ u, D.χ u = D.χ t → P u) ∧ ∀ x i, σ (proj Γ x,i) = true →
      D.Q.π (ι x) ∈ thickening ε S ∧ D.Q.π (ι (x+d i)) ∈ thickening ε S := by
  obtain ⟨σ,_,t,hw,hne,hp,he,_⟩ := hr
  have hm (p : T) (h : p ∈ R) : p ∈ thickening ε (S : Set T) :=
    mem_thickening_iff.mpr (near_point hd h)
  refine ⟨σ,t,?_,hne,hp,fun x i h => ⟨hm _ (he x i h).1,hm _ (he x i h).2⟩⟩
  clear hne hp
  induction hw with
  | single x y p hx t ht => exact .single x y p (hm _ hx) t ht
  | join _ _ ih ij => exact .join ih ij

end IsingCost.Deck

#print axioms IsingCost.Deck.project_link
#print axioms IsingCost.Deck.stay
#print axioms IsingCost.Deck.long_arm
#print axioms IsingCost.Deck.Selected.observed
#print axioms IsingCost.Deck.Selected.near
