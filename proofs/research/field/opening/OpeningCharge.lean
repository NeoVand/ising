import OpeningCost

/-! A fixed seam record loses at most one bit per face edge. The old
parity is recoverable by reversing the prescribed toggle. An even edge
can have been absent or occupied. -/
noncomputable section
open IsingCover IsingCover.Graph FieldParity Finset Real
open scoped Classical
namespace Opening
variable {V E : Type*} {G : Graph V E} {b d : StateOn E}
  {f h q : Mask E} {u v : V}

def Same (f : Mask E) (b d : StateOn E) := ∀ i, f i = true → b i = d i

theorem Same.seam (hf : Same f b d) :
    meet (odd b) f = meet (odd d) f := by
  funext i
  cases he : f i <;> simp [meet,he,odd]
  rw [hf i he]

variable [Fintype E]

def bits (h : Mask E) (b : StateOn E) : sites h → Bool := fun e => active b e.val

theorem splice_injective (hs : Same f b d)
    (he : splice b f h q = splice d f h q) (hk : bits h b = bits h d) : b = d := by
  funext i
  by_cases hf : f i = true
  · exact hs _ hf
  have hi := congrFun he i
  by_cases hh : h i = true
  · have hc : active b i = active d i := congrFun hk ⟨i,(mem_sites _).mpr hh⟩
    simp only [splice,ite_eq_right hf,ite_eq_left hh,Option.some.injEq] at hi
    rcases hp : b i with _|(_|_) <;> rcases ht : d i with _|(_|_) <;>
      cases hv : q i <;> simp_all [active,odd]
  · simpa [splice,hf,hh] using hi

variable {I J : Finset (StateOn E)} {Y : StateOn E → ℝ}

theorem splice_sum (hn : ∀ d, 0 ≤ Y d)
    (hs : ∀ b ∈ I, ∀ d ∈ I, Same f b d) (hout : ∀ b ∈ I, splice b f h q ∈ J) :
    (∑ b ∈ I, Y (splice b f h q)) ≤ (2:ℝ)^(sites h).card * ∑ d ∈ J, Y d := by
  let encode := fun b => (bits h b,splice b f h q)
  have hi : Set.InjOn encode ↑I := by
    intro b hb d hd he
    exact splice_injective (hs b hb d hd) (congrArg Prod.snd he) (congrArg Prod.fst he)
  have hsub : I.image encode ⊆ univ ×ˢ J := by
    intro z hz
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hz
    exact mem_product.mpr ⟨mem_univ _,hout b hb⟩
  have hu := sum_le_sum_of_subset_of_nonneg (f := fun z => Y z.2) hsub
    (fun z _ _ => hn z.2)
  rw [sum_image hi,sum_product] at hu
  simpa [encode,Fintype.card_fun] using hu

variable [Fintype V]

theorem fixed_correction (hs : Separate f h) (hc : Closed G b)
    (hn : signal (meet (odd b) f) ≠ 1) (hr : Routes G b f h u v) :
    ∃ q, Below q h ∧ ∀ d, Same f d b → Closed G d →
      Parity G (asConfig (splice d f h q)) (signs {u} {v}) := by
  obtain ⟨q,hq,hp⟩ := correction hc hs hn hr
  refine ⟨q,hq,fun d he hd x => ?_⟩
  have ht := hp x
  rw [as_boundary,splice_odd hs hq,chain_plus,hc x,chain_plus] at ht
  rw [as_boundary,splice_odd hs hq,chain_plus,hd x,chain_plus,he.seam]
  exact ht

end Opening
#print axioms Opening.Same.seam
#print axioms Opening.splice_injective
#print axioms Opening.splice_sum
#print axioms Opening.fixed_correction
