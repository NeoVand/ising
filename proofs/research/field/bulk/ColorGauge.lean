import ColorPenalty
noncomputable section
open IsingCover IsingCover.Graph FieldParity Real Finset
open scoped Classical
namespace FieldColor
variable {V E : Type*} (G : Graph V E) (a : Config V E)
variable [Fintype V] [Fintype E] [DecidableEq V]


def Local (f : Mask E) (n : ℕ) :=
  ∀ D : Finset V, D.card < n → ∃ g : Spin V,
    ∀ e, G.src e ∈ D → G.dst e ∈ D → f e = xor (g (G.src e)) (g (G.dst e))

theorem neutral {f : Mask E} {n : ℕ} (hf : Local G f n)
    (ha : FieldParity.Empty G a) (r : {r // Roots G a r})
    (hs : (cluster G a r).card < n) : flux G a f (mark G a r) = 1 := by
  obtain ⟨g,hg⟩ := hf _ hs
  let x := fun v => g v && mark G a r v
  rw [← ha x]
  refine prod_congr rfl ?_
  rintro (v|e) _
  · by_cases h : FieldParity.rep G a v = r
    · simp [r.property.2 v h,phase]
    · simp [left,right,twist,mark,x,h,phase,ε]
  · by_cases h : a (.inr e) = none
    · simp [h,phase]
    have he := edge_rep G a h
    by_cases h' : FieldParity.rep G a (G.src e) = r
    · have hu := he.symm.trans h'
      have eq := hg e (by simp [cluster,h']) (by simp [cluster,hu])
      simp [twist,left,right,mark,x,hu,h',eq]
    · have hu : FieldParity.rep G a (G.dst e) ≠ r := by rwa [← he]
      simp [twist,left,right,mark,x,h',hu]

omit [DecidableEq V] in
theorem lower_sign (f : Mask E) (x : Spin V) : -1 ≤ flux G a f x := by
  have he : |flux G a f x| = 1 := by
    rw [flux,abs_prod]
    apply prod_eq_one
    intro i _
    simp only [phase,ε]
    split_ifs <;> norm_num
  exact (abs_le.mp he.le).1

omit [Fintype E] in
theorem count (n : ℕ) :
    let s := (univ : Finset {r // Roots G a r}).filter fun r => n ≤ (cluster G a r.val).card
    s.card * n ≤ Fintype.card V := by
  intro s
  let t := s.image (fun r => r.val)
  have ht : t.card = s.card := card_image_of_injective _ Subtype.val_injective
  have h : ∑ r, (cluster G a r).card = Fintype.card V := by
    simpa [cluster] using (sum_fiberwise (univ : Finset V) (FieldParity.rep G a) (fun _ => 1 : V → ℕ))
  rw [← ht,← h, ← Nat.nsmul_eq_mul,← sum_const]
  apply le_trans _ (sum_le_sum_of_subset (subset_univ t))
  apply sum_le_sum
  intro i hi
  obtain ⟨r,hr,rfl⟩ := mem_image.mp hi
  exact (mem_filter.mp hr).2

end FieldColor
#print axioms FieldColor.neutral
#print axioms FieldColor.lower_sign
#print axioms FieldColor.count
