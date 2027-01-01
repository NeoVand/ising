import LocalTail
noncomputable section
namespace FieldParity.Local
open IsingCover IsingCover.Graph Finset Real
open scoped Classical
variable {V E : Type*} (G : Graph V E) (a : Config V E)

variable [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

/-- Endpoint exponential moment, with no loss of exponent from summing tails. -/
theorem pinned_tilt (hK : ∀ i, 0 ≤ G.K i) {h : ℝ} (hp : 0 ≤ h) (hh : ∀ v, h ≤ G.h v)
    (A B : Finset V) (x : V) :
    (∑ z ∈ univ.filter (fun b => pinned G A B b ∧ Free G b (rep G b x)),
      (1 + cosh (2*h)^(block G z x).card) * mass G z) ≤ 2 * (spinSum G A * spinSum G B) := by
  rw [← pinned_sum]
  let P := fun b => pinned G A B b ∧ Free G b (rep G b x)
  let Q := pinned G A B
  have he (b) (hb : P b) := hb.2
  have hQ (b) (hb : P b) (T) (ht : T ⊆ block G b x) := pinned_fill G b A B x hb.2 hb.1 T ht
  have hL (b) (_hb : P b) := product_floor G b hp hh x (le_refl _)
  have hg := fun i => hp.trans (hh i)
  let W := (univ.filter P).sigma fun b => (block G b x).powerset
  let f : (Σ _ : Config V E, Finset V) → Config V E := fun p => fill p.1 p.2
  let g : Config V E → (Σ _ : Config V E, Finset V) := fun b =>
    ⟨Sum.elim (fun v => if v ∈ block G b x then none else b (.inl v)) (fun e => b (.inr e)),
      (block G b x).filter (fun v => b (.inl v) ≠ none)⟩
  have hinv : ∀ p ∈ W, g (f p) = p := by
    rintro ⟨b,T⟩ hp
    obtain ⟨hb,hT⟩ := mem_sigma.mp hp
    obtain ⟨hu,hv⟩ := recover G b x (he b (mem_filter.mp hb).2) T (mem_powerset.mp hT)
    simp only [g,f,hv,hu]
  have hi : Set.InjOn f ↑W := by
    intro p hp q hq h
    exact (hinv p hp).symm.trans ((congrArg g h).trans (hinv q hq))
  have hs : W.image f ⊆ univ.filter Q := by
    intro b hb
    obtain ⟨⟨c,T⟩,hc,rfl⟩ := mem_image.mp hb
    obtain ⟨hc',hT⟩ := mem_sigma.mp hc
    exact mem_filter.mpr ⟨mem_univ _,hQ c (mem_filter.mp hc').2 _ (mem_powerset.mp hT)⟩
  calc
    _ ≤ 2 * ∑ p ∈ W, mass G (f p) := by
      unfold W
      rw [sum_sigma,mul_sum]
      apply sum_le_sum
      intro b hb
      have hp := (mem_filter.mp hb).2
      rw [show (∑ t ∈ (block G b x).powerset, mass G (f ⟨b,t⟩)) =
         ∑ t ∈ (block G b x).powerset, mass G (fill b t) from rfl,
         fiber G b x (he b hp),mul_comm (1 + cosh (2*h)^(block G b x).card)]
      exact mul_le_mul_of_nonneg_left (by gcongr; exact hL b hp) (mass_nonneg G hK hg b)
    _ ≤ _ := by
      rw [← sum_image hi]
      exact mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg hs
        (fun b _ _ => mass_nonneg G hK hg b)) (by norm_num)

end FieldParity.Local
#print axioms FieldParity.Local.pinned_tilt
