import GlueDelete

/-! Two separated sets of sites imply separated bond supports.
The loss of two lattice steps comes from moving to incident endpoints. -/
noncomputable section
namespace FieldGlue
open Finset IsingCover FieldParity.Local Real
open scoped Classical
variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable {G : Graph V E} {A B C D : Finset V} {d : ℕ}

omit [Fintype V] [DecidableEq E] in
theorem touched {i : E} (hi : i ∉ keep G A) :
    ∃ x ∈ A, x = G.src i ∨ x = G.dst i := by
  by_cases h : G.src i ∈ A
  · exact ⟨_,h,Or.inl rfl⟩
  · exact ⟨G.dst i,by simpa [keep,h] using hi,Or.inr rfl⟩

omit [Fintype V] [DecidableEq E] in
theorem far_of_apart (hk : ∀ i, 0 < G.K i) (ha : Apart G B A (d+2)) :
    Far G A B d := by
  refine ⟨?_,?_,?_⟩
  · refine disjoint_left.mpr (fun i hi hj => ?_)
    obtain ⟨_,_,hp⟩ := ha i hi i hj
    omega
  · intro i
    by_contra! h
    obtain ⟨x,hx,h1⟩ := touched h.1
    obtain ⟨y,hy,h2⟩ := touched h.2
    obtain ⟨p,hp,hxy⟩ := ha x hx y hy
    have := hp i (hk i).ne'
    rcases h1 with rfl|rfl <;> rcases h2 with rfl|rfl <;> omega
  · intro i hi j hj u hu v hv
    obtain ⟨x,hx,h1⟩ := touched hj
    obtain ⟨y,hy,h2⟩ := touched hi
    obtain ⟨p,hp,hxy⟩ := ha x hx y hy
    refine ⟨p,hp,?_⟩
    have hb {i : E} {x y : V} (h : x ∈ foot G i) (h' : y = G.src i ∨ y = G.dst i) :
        p x ≤ p y + 1 ∧ p y ≤ p x + 1 := by
      have he := hp i (hk i).ne'
      unfold foot at h
      split at h
      · simp at h
      · simp only [mem_insert,mem_singleton] at h
        rcases h with rfl|rfl <;> rcases h' with rfl|rfl <;> omega
    have := hb hu h1
    have := hb hv h2
    omega

theorem opposite (hk : ∀ i, 0 < G.K i) {h : ℝ} (hp : 0 ≤ h) (hh : ∀ v, h ≤ G.h v)
    (ac : Apart G C A (d+2)) (bd : Apart G D B (d+2))
    {e : ℝ} (he : (Fintype.card E:ℝ)^2 * cost h d ≤ e) :
    IsingCyclic.Opposite (pot G) A B C D e := by
  have key {X Y : Finset V} (hxy : Apart G Y X (d+2)) (S) :
      0 ≤ IsingCyclic.mixed (pot G) S X Y ∧ IsingCyclic.mixed (pot G) S X Y ≤ e := by
    obtain ⟨hl,hr⟩ := pot_bound G (fun i => (hk i).le) hp hh (far_of_apart hk hxy) S
    exact ⟨hl,hr.trans he⟩
  exact ⟨pot_zero G,key bd _,key ac _,key ac _,key ac _⟩

end FieldGlue
#print axioms FieldGlue.touched
#print axioms FieldGlue.far_of_apart
#print axioms FieldGlue.opposite

