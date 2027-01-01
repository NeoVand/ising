import SpinVisibility

/-! A nonzero state invariant under translations and odd under exchange
of the two axes. Configurations are represented by subsets of the layer. -/
noncomputable section
open Finset
open scoped Classical
namespace SpinVisibility

variable {G : Type}

def line (p : G × G → G) (s : Finset (G × G)) : Prop :=
  ∀ i ∈ s, ∀ j ∈ s, p i = p j

def stripe (s : Finset (G × G)) : ℝ :=
  (if line Prod.fst s then (1 : ℝ) else 0) -
  (if line Prod.snd s then (1 : ℝ) else 0)

theorem line_map (p q : G × G → G) (e : (G × G) ≃ (G × G))
    (s : Finset (G × G)) (h : ∀ i j, p (e i) = p (e j) ↔ q i = q j) :
    line p (s.map e.toEmbedding) ↔ line q s := by
  constructor
  · intro a i hi j hj
    exact (h i j).mp (a _ (mem_map_of_mem e.toEmbedding hi) _ (mem_map_of_mem e.toEmbedding hj))
  · intro a i hi j hj
    obtain ⟨x,hx,rfl⟩ := mem_map.mp hi
    obtain ⟨y,hy,rfl⟩ := mem_map.mp hj
    exact (h x y).mpr (a x hx y hy)

theorem odd (s : Finset (G × G)) :
    stripe (s.map (Equiv.prodComm G G).toEmbedding) = -stripe s := by
  have a : line Prod.fst (s.map (Equiv.prodComm G G).toEmbedding) ↔ line Prod.snd s := by
    exact line_map _ _ _ s (fun _ _ => Iff.rfl)
  have b : line Prod.snd (s.map (Equiv.prodComm G G).toEmbedding) ↔ line Prod.fst s := by
    exact line_map _ _ _ s (fun _ _ => Iff.rfl)
  simp only [stripe,a,b,neg_sub]

theorem uniform [AddCommGroup G] (s : Finset (G × G)) (t : G × G) :
    stripe (s.map (Equiv.addLeft t).toEmbedding) = stripe s := by
  have a : line Prod.fst (s.map (Equiv.addLeft t).toEmbedding) ↔ line Prod.fst s := by
    exact line_map _ _ _ s (fun _ _ => add_right_inj _)
  have b : line Prod.snd (s.map (Equiv.addLeft t).toEmbedding) ↔ line Prod.snd s := by
    exact line_map _ _ _ s (fun _ _ => add_right_inj _)
  simp only [stripe,a,b]

theorem nonzero [DecidableEq G] [Nontrivial G] :
    ∃ s : Finset (G × G), stripe s = 1 := by
  obtain ⟨i,j,hij⟩ := exists_pair_ne G
  refine ⟨{(i,i),(i,j)},?_⟩
  simp [stripe,line,hij]

theorem silent [Fintype G] [DecidableEq G] (v : Finset (G × G) → ℝ)
    (h : ∀ s, v (s.map (Equiv.prodComm G G).toEmbedding) = v s) :
    ∑ i, v i * stripe i = 0 :=
  invisible (Equiv.finsetCongr (Equiv.prodComm G G)) v stripe h odd

end SpinVisibility
#print axioms SpinVisibility.line_map
#print axioms SpinVisibility.odd
#print axioms SpinVisibility.uniform
#print axioms SpinVisibility.nonzero
#print axioms SpinVisibility.silent
