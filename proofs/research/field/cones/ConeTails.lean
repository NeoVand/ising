import ConePhysical

/-! The exceptional size event is bounded with the actual finite-field
constant. A port may be prescribed without being an odd source. -/
noncomputable section
open Finset IsingCover FieldParity FieldParity.Local Real
open scoped Classical
namespace ConeMass
variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
  (G : Graph V E) {M : Finset V} {u v : V} {h : ℝ}

theorem tail_at (hk : ∀ e, 0 ≤ G.K e) (hp : 0 ≤ h) (hh : ∀ v, h ≤ G.h v)
    (s : ℕ) (P : Mark V E → Prop) (hu : ∀ x, Valid G M x → P x → u ∈ x.1)
    (hs : ∀ x, P x → s ≤ x.1.card) :
    Chart.mass G M P ≤ 2 / (1 + cosh (2*h)^s) := by
  rw [disintegrate_at G P hu]
  apply le_trans _ (size_tail G hk hp hh M ∅ u s)
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  apply sum_le_sum_of_subset_of_nonneg _ (fun z _ _ => mass_nonneg G hk (fun i => hp.trans (hh i)) z)
  intro z hz
  simp only [mem_filter] at hz
  obtain ⟨_,⟨hp,hf,_⟩,hsize⟩ := hz
  have hp' : pinned G M ∅ z := by
    have he : signs M ∅ = source M := by ext; simp [signs,source]
    exact ⟨he.symm ▸ hp,by simp [Pass,base_flux,source]⟩
  exact mem_filter.mpr ⟨mem_univ _,hp',hf,hs _ hsize⟩

theorem size_bound (hk : ∀ e, 0 ≤ G.K e) (hp : 0 ≤ h) (hh : ∀ v, h ≤ G.h v)
    (hu : u ∈ M) (s : ℕ) :
    Chart.mass G M (fun x => s ≤ x.1.card) ≤ 2 / (1 + cosh (2*h)^s) := by
  exact tail_at G hk hp hh s _ (fun _ hx _ => hx.marks hu) (fun _ h => h)

theorem total_le (hk : ∀ e, 0 ≤ G.K e) (hh : ∀ v, 0 ≤ G.h v) (hu : u ∈ M) :
    Chart.total G M ≤ 1 := by
  simpa [Chart.mass,Chart.total,show (2:ℝ)/(1+1)=1 by norm_num] using size_bound G hk le_rfl hh hu 0

theorem several (hk : ∀ e, 0 ≤ G.K e) (hh : ∀ v, 0 ≤ G.h v)
    (A B : Finset V) (hd : Disjoint A B) (hb : Odd B.card) :
    Chart.total G (A ∪ B) ≤
      spinJoint G A B / G.Z - spinSum G A / G.Z * (spinSum G B / G.Z) := by
  obtain ⟨u,hu⟩ := card_pos.mp hb.pos
  rw [total_eq G (show u ∈ A ∪ B from mem_union_right _ hu),FieldParity.covariance,←sum_filter]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  apply sum_le_sum_of_subset_of_nonneg _ (fun z _ _ => mass_nonneg G hk hh z)
  intro z hz
  obtain ⟨hp,hf,hs⟩ := (mem_filter.mp hz).2
  have he : source (A∪B) = signs A B := by
    funext s
    exact prod_union hd
  rw [he] at hp
  refine mem_filter.mpr ⟨mem_univ _,hp,mark G z _,valid_mark _ _ hf,?_⟩
  have h : source B (mark G z (rep G z u)) = ∏ _ ∈ B, (-1:ℝ) := by
    apply prod_congr rfl
    intro b h
    have hr := (mem_block _ _ _ _).mp (hs (mem_union_right _ h))
    simp [mark,hr,ε]
  rw [h,prod_const,hb.neg_one_pow]
  norm_num

end ConeMass
#print axioms ConeMass.tail_at
#print axioms ConeMass.size_bound
#print axioms ConeMass.total_le
#print axioms ConeMass.several
