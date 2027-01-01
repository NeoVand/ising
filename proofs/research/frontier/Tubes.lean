import Cover
/-! Local representatives count a union of lifted tubes. The order only
depends on the base labels. No global consistency of sheet names between
overlapping charts is needed. -/
open IsingCover Finset
open scoped Classical
noncomputable section
namespace IsingTubes
variable {E V I : Type} [Fintype I]

structure Atlas (E I : Type) where
  event : I → Mask E → Prop
  rank : I → ℕ
  near : I → I → Prop

namespace Atlas
variable (a : Atlas E I)
def hit (ω : Mask E) := ∃ i, a.event i ω
def rep (i : I) (ω : Mask E) :=
  a.event i ω ∧ ∀ j, a.rank j < a.rank i → a.near i j → ¬a.event j ω
def bad (ω : Mask E) :=
  ∃ i j, a.event i ω ∧ a.event j ω ∧ i ≠ j ∧
    (a.rank i = a.rank j ∨ ¬a.near i j)

theorem exists_rep {ω : Mask E} (h : a.hit ω) : ∃ i, a.rep i ω := by
  let s := univ.filter fun i => a.event i ω
  obtain ⟨i,hi⟩ := h
  have hn : s.Nonempty := ⟨i, mem_filter.mpr ⟨mem_univ _,hi⟩⟩
  obtain ⟨x,hx,hm⟩ := exists_min_image s a.rank hn
  exact ⟨x,(mem_filter.mp hx).2, fun j hj _ he =>
    not_lt_of_ge (hm j (mem_filter.mpr ⟨mem_univ _,he⟩)) hj⟩

omit [Fintype I] in
theorem unique {ω : Mask E} (h : ¬ a.bad ω) {i j} (hi : a.rep i ω) (hj : a.rep j ω) :
    i = j := by
  by_contra ne
  rcases lt_trichotomy (a.rank i) (a.rank j) with l | e | g
  · exact h ⟨j,i,hj.1,hi.1,Ne.symm ne,Or.inr (fun u => hj.2 i l u hi.1)⟩
  · exact h ⟨i,j,hi.1,hj.1,ne,Or.inl e⟩
  · exact h ⟨i,j,hi.1,hj.1,ne,Or.inr (fun u => hi.2 j g u hj.1)⟩

theorem count (ω : Mask E) :
    |(∑ i, Graph.ind (a.rep i) ω) - Graph.ind a.hit ω| ≤
      Fintype.card I * Graph.ind a.bad ω := by
  by_cases hh : a.hit ω
  · obtain ⟨i,hi⟩ := a.exists_rep hh
    have h1 : Graph.ind a.hit ω = 1 := by simp [Graph.ind,hh]
    rw [h1]
    by_cases hb : a.bad ω
    · have h2 : Graph.ind a.bad ω = 1 := by simp [Graph.ind,hb]
      have h3 : Graph.ind (a.rep i) ω = 1 := by simp [Graph.ind,hi]
      have hlo := single_le_sum (f:=fun j => Graph.ind (a.rep j) ω)
        (fun j _ => Graph.ind_pos _ _) (mem_univ i)
      rw [h3] at hlo
      have hu : (∑ j, Graph.ind (a.rep j) ω) ≤ (Fintype.card I : ℝ) := by
        refine (sum_le_sum (g:=fun _ => (1:ℝ)) ?_).trans_eq (by simp)
        intro j _
        simp only [Graph.ind]
        split <;> norm_num
      rw [h2,mul_one,abs_of_nonneg (sub_nonneg.mpr hlo)]
      linarith
    · rw [sum_eq_single i]
      · simp [Graph.ind,hi,hb]
      · intro j _ hne
        have hj : ¬a.rep j ω := fun v => hne (a.unique hb v hi)
        simp [Graph.ind,hj]
      · simp
  · have hr (i : I) : ¬ a.rep i ω := fun v => hh ⟨i,v.1⟩
    have hb : ¬a.bad ω := by rintro ⟨i,_,hi,_⟩; exact hh ⟨i,hi⟩
    simp [Graph.ind,hr,hh,hb]

variable [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable (G : Graph V E)
omit [Fintype I] in
lemma mass (A : Mask E → Prop) :
    (∑ ω, Graph.ind A ω * G.mass ω) = G.prob A * G.Z^2 := by
  rw [Graph.prob,div_mul_cancel₀ _ (pow_ne_zero _ G.Z_pos.ne')]
  exact sum_congr rfl fun ω _ => by by_cases h : A ω <;> simp [Graph.ind,h]

theorem local_union (hK : ∀ e, 0 ≤ G.K e) :
    |(∑ i, G.prob (a.rep i)) - G.prob a.hit| ≤
       Fintype.card I * G.prob a.bad := by
  apply (mul_le_mul_iff_left₀ (pow_pos G.Z_pos 2)).mp
  rw [← abs_of_pos (pow_pos G.Z_pos 2),← abs_mul,abs_of_pos (pow_pos G.Z_pos 2),
      sub_mul, sum_mul,← mass, mul_assoc,← mass]
  simp_rw [← mass G]
  rw [sum_comm,← sum_sub_distrib,mul_sum]
  refine (abs_sum_le_sum_abs ..).trans (sum_le_sum ?_)
  intro ω _
  rw [← sum_mul,← sub_mul,abs_mul,abs_of_nonneg (G.mass_nonneg hK ω),← mul_assoc]
  exact mul_le_mul_of_nonneg_right (a.count ω) (G.mass_nonneg hK ω)


/-- The union probability on a cover is b times the base probability
up to local comparison errors and separated simultaneous hits. -/
theorem lifted {F W S : Type} [Fintype F] [Fintype W] [Fintype S]
    [DecidableEq W] [DecidableEq F] (b : Atlas F (I × S)) (H : Graph W F)
    (hK : ∀ e, 0 ≤ G.K e) (hJ : ∀ e, 0 ≤ H.K e) {δ : ℝ}
    (h : ∀ i s, |H.prob (b.rep (i,s)) - G.prob (a.rep i)| ≤ δ) :
    |H.prob b.hit - Fintype.card S * G.prob a.hit| ≤
      Fintype.card (I × S) * (H.prob b.bad + δ + G.prob a.bad) := by
  have lhs := b.local_union H hJ
  have rhs := a.local_union G hK
  let Q := ∑ i, G.prob (a.rep i)
  let R := ∑ i, H.prob (b.rep i)
  have he : (Fintype.card S : ℝ)*Q = ∑ z : I × S, G.prob (a.rep z.1) := by
    rw [Fintype.sum_prod_type]
    simp [Q,mul_sum]
  have middle : |R - Fintype.card S * Q| ≤ (Fintype.card (I × S) : ℝ)*δ := by
    unfold R
    rw [he,← sum_sub_distrib]
    exact (abs_sum_le_sum_abs ..).trans ((sum_le_sum
      (g:=fun _ => δ) (fun z _ => h z.1 z.2)).trans_eq (by simp))
  have r := mul_le_mul_of_nonneg_left rhs (Nat.cast_nonneg (α:=ℝ) (Fintype.card S))
  rw [← abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) (Fintype.card S)),← abs_mul,
      abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) (Fintype.card S))] at r
  change |R - _| ≤ _ at lhs
  change |(Fintype.card S:ℝ) * (Q - _)| ≤ _ at r
  rw [Fintype.card_prod, Nat.cast_mul] at lhs middle ⊢
  obtain ⟨a₁,a₂⟩ := abs_le.mp lhs
  obtain ⟨b₁,b₂⟩ := abs_le.mp middle
  obtain ⟨c₁,c₂⟩ := abs_le.mp r
  rw [abs_le]
  constructor <;> linarith

end Atlas
end IsingTubes
#print axioms IsingTubes.Atlas.exists_rep
#print axioms IsingTubes.Atlas.unique
#print axioms IsingTubes.Atlas.count
#print axioms IsingTubes.Atlas.mass
#print axioms IsingTubes.Atlas.local_union
#print axioms IsingTubes.Atlas.lifted

