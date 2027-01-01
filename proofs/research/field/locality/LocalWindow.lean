import LocalScreen
noncomputable section
namespace FieldParity.Local
open IsingCover IsingCover.Graph Finset Real Filter Topology
open scoped Classical

variable {U : Type*} [DecidableEq U] (k : U → U → ℝ)
variable {Λ Ω : Finset U} (hl : Λ ⊆ Ω)

def valPair (Ω : Finset U) : (Ω × Ω) → U × U := fun t => (t.1.val,t.2.val)

def edgeWindow (k : U → U → ℝ) (Λ : Finset U) (p : U × U) :=
  k p.1 p.2 ≠ 0 ∧ ¬(p.1 ∈ Λ ↔ p.2 ∈ Λ)

theorem edge_val {i : Ω × Ω} (hi : i ∈ boundaryEdges (inc hl) (boxK k Ω)) :
    edgeWindow k Λ (valPair Ω i) := by
  obtain ⟨hn,hk⟩ := (mem_filter.mp hi).2
  refine ⟨hk,?_⟩
  change ¬(i.1.val ∈ Λ ↔ i.2.val ∈ Λ)
  intro he
  apply hn
  by_cases h : i.1.val ∈ Λ
  · exact mem_union_left _ (Finset.mem_map.mpr
      ⟨(⟨i.1.val,h⟩,⟨i.2.val,he.mp h⟩),mem_univ _,rfl⟩)
  · refine mem_union_right _ (mem_filter.mpr ⟨mem_univ _,?_,?_⟩)
    · rintro ⟨x,hx⟩
      have hv : x.val = i.1.val := congrArg (fun v : Ω => v.val) hx
      exact h (hv ▸ x.property)
    · rintro ⟨x,hx⟩
      have hv : x.val = i.2.val := congrArg (fun v : Ω => v.val) hx
      exact h (he.mpr (hv ▸ x.property))

theorem window_count {B : Finset (U × U)} (hb : ∀ p, edgeWindow k Λ p → p ∈ B) :
    (boundaryEdges (inc hl) (boxK k Ω)).card ≤ B.card := by
  apply card_le_card_of_injOn (valPair Ω)
  · exact fun i hi => hb _ (edge_val k hl hi)
  · intro i _ j _ he
    exact Prod.ext (Subtype.ext (congrArg Prod.fst he)) (Subtype.ext (congrArg Prod.snd he))

theorem window_apart (h : ℝ) {p : U → ℤ}
    (hs : ∀ x y, k x y ≠ 0 → p x ≤ p y + 1 ∧ p y ≤ p x + 1)
    {A : Finset U} {d : ℕ}
    (hd : ∀ i, edgeWindow k Λ i → ∀ y ∈ A, p i.1 + d ≤ p y ∧ p i.2 + d ≤ p y)
    {i : Ω × Ω} (hi : i ∈ boundaryEdges (inc hl) (boxK k Ω)) :
    Apart (boxNet h k Ω) (A.subtype (· ∈ Ω)) (foot (boxNet h k Ω) i) d := by
  intro x hx y hy
  refine ⟨fun v => p v.val,fun j => hs _ _,?_⟩
  rw [mem_subtype] at hy
  obtain ⟨ha,hb⟩ := hd _ (edge_val k hl hi) y.val hy
  unfold foot at hx
  split at hx
  · contradiction
  · simp only [mem_insert,mem_singleton] at hx
    rcases hx with rfl|rfl
    · exact ha
    · exact hb

theorem local_bulk {h : ℝ} (hp : 0 ≤ h) (hk : ∀ x y, 0 ≤ k x y)
    {A : Finset U} (ha : A ⊆ Λ) {B : Finset (U × U)}
    (hb : ∀ i, edgeWindow k Λ i → i ∈ B) {p : U → ℤ}
    (hs : ∀ x y, k x y ≠ 0 → p x ≤ p y + 1 ∧ p y ≤ p x + 1)
    {d : ℕ} (hd : ∀ i, edgeWindow k Λ i → ∀ y ∈ A, p i.1 + d ≤ p y ∧ p i.2 + d ≤ p y) :
    0 ≤ bulk h k A - momentAt h k A Λ ∧
    bulk h k A - momentAt h k A Λ ≤ B.card * cost h d := by
  apply isClosed_Icc.mem_of_tendsto ((limit h k hp hk A).sub_const _)
  filter_upwards [eventually_ge_atTop Λ] with Ω hL
  have hl : Λ ⊆ Ω := hL
  have ht := screen (inc hl) h (boxK k Λ) (boxK k Ω) hp (fun u v => hk _ _)
    (fun _ _ => rfl) (A.subtype (· ∈ Λ)) (d:=d) (by
      rw [inc_sub ha hl]
      exact fun _ hi => window_apart k hl h hs hd hi)
  rw [inc_sub ha hl] at ht
  change 0 ≤ momentAt h k A Ω - _ ∧ momentAt h k A Ω - _ ≤ _
  rw [momentAt,momentAt,ite_eq_left (ha.trans hl),ite_eq_left ha]
  exact ⟨ht.1,ht.2.trans (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (window_count k hl hb)) (cost_pos _ _).le)⟩

end FieldParity.Local
#print axioms FieldParity.Local.edge_val
#print axioms FieldParity.Local.window_count
#print axioms FieldParity.Local.window_apart
#print axioms FieldParity.Local.local_bulk
