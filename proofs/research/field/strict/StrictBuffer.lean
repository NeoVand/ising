import StrictLift

/-! A quantitative replacement for the straight-tube lemma.
A short loop cannot approach a different translate of its lift even
when the ambient correlation norm has flat faces. -/
open Finset Metric
open scoped Classical
noncomputable section
namespace IsingCost
variable {A T : Type*} [NormedAddCommGroup A] [MetricSpace T]
  {Λ Δ : AddSubgroup A} {m L ρ : ℝ}

/-- Paired points have no near translate except at zero or the loop period. -/
theorem Fits.separate {t u l : A} (hs : ∀ w ∈ Δ, w ≠ 0 → m ≤ ‖w‖)
    (ht : t ∈ Δ) (hl : l ∈ Δ) (hf : Fits t (L+ρ) u)
    (hL : L + 65*ρ < 2*m) (hn : ‖u-l‖ ≤ 32*ρ) : l = 0 ∨ l = t := by
  by_contra! h
  have ha := hs l hl h.1
  have hb := hs (t-l) (Δ.sub_mem ht hl) (sub_ne_zero.mpr (Ne.symm h.2))
  have he := norm_sub_le u (u-l)
  rw [sub_sub_cancel] at he
  have hd := norm_add_le (t-u) (u-l)
  rw [sub_add_sub_cancel] at hd
  unfold Fits at hf
  linarith

def Separate (Δ : AddSubgroup A) (K : Set A) (t : A) (ρ : ℝ) :=
  ∀ x ∈ K, ∀ y ∈ K, ∀ l ∈ Δ, ‖x-y-l‖ ≤ 32*ρ → l = 0 ∨ l = t ∨ l = -t

def Buffered (Q : Projection Λ T) (Δ : AddSubgroup A) (P : Λ → Prop)
    (L ρ r : ℝ) (S : Set T) :=
  ∃ t : Λ, P t ∧ ‖(t:A)‖ ≤ L+ρ ∧ ∃ K : Set A, Separate Δ K t ρ ∧
    ∀ p ∈ S, ∃ z ∈ K, dist p (Q.π z) < r

theorem Paired.separate {t : A} {K : Set A} {R : ℝ}
    (h : Paired t R K) (hs : ∀ w ∈ Δ, w ≠ 0 → m ≤ ‖w‖)
    (ht : t ∈ Δ) (hR : R ≤ L+ρ) (hL : L + 65*ρ < 2*m) :
    Separate Δ K t ρ := by
  intro x hx y hy l hl hn
  rcases h x hx y hy with h|h
  · have hn' : ‖y-x- -l‖ ≤ 32*ρ := by
      rw [show y-x- -l = -(x-y-l) by abel,norm_neg]
      exact hn
    rcases Fits.separate hs ht (Δ.neg_mem hl) (le_trans h hR) hL hn' with h|h
    · exact Or.inl (neg_eq_zero.mp h)
    · exact Or.inr (Or.inr (neg_eq_iff_eq_neg.mp h))
  exact (Fits.separate hs ht hl (le_trans h hR) hL hn).imp_right Or.inl

namespace Charts
theorem buffer_gain (hΛ : Λ ≤ Δ) (hs : ∀ w ∈ Δ, w ≠ 0 → m ≤ ‖w‖)
    (hρ : 0 < ρ) (hL : L+65*ρ < 2*m) (P : Λ → Prop)
    (hmin : ∀ t, P t → L ≤ ‖(t:A)‖) :
    ∃ η > 0, ∀ (V E H : Type*) [AddCommGroup H] [Fintype H]
      (G : Network V E H) (C : Charts G Λ) (Q : Projection Λ T)
      (d : ℕ) (_ : Fintype.card H ≤ 2^d) (a : ℝ) (_ : 0 ≤ a) (_ : a ≤ ρ) (_ : d*a ≤ η)
      (_ : ∀ v, C.D v ≤ a) (S : Set T) (F : Finset V)
      (_ : C.Covers Q S F) (_ : HasArm S ρ) (_ : ¬ Buffered Q Δ P L ρ (3*ρ) S)
      (s : Finset E) (_ : G.active s ⊆ F) (_ : G.boundary s = 0) (_ : G.residue s ≠ 0)
      (_ : ∀ t : Λ, C.χ t = G.residue s → P t),
      L+η ≤ ∑ v ∈ F, C.D v := by
  let η := ρ/4
  have hη : 0 < η := by unfold η; positivity
  have h₃ : 2*η < ρ := by unfold η; linarith
  have h₂ : L+2*η < 2*m := by linarith
  have hs' (t : Λ) (ht : t ≠ 0) : m ≤ ‖(t:A)‖ :=
    hs t (hΛ t.2) (fun he => ht (Subtype.ext he))
  refine ⟨η,hη,?_⟩
  intro V E H _ _ G C Q d hd a ha har hda hD S F hc harm hfar s hF hb hn hP
  obtain ⟨r,hr,hrd,hrb,hres,hcost,_⟩ := C.recover hd hb ha hD
  have hsub := (G.active_mono hr).trans hF
  have htot := sum_le_sum_of_subset_of_nonneg hsub (f:=C.D) (fun v _ _ => C.nonneg v)
  by_contra! hlt
  have hsmall : G.cost C.D r < L+2*η := by linarith
  have hne : r.Nonempty := by
    by_contra! he
    rw [he] at hres
    exact hn (by rw [← hres]; simp [Network.residue])
  obtain ⟨t,x,hpoly⟩ := C.one_lift hrd hrb hne hs' (hsmall.trans h₂)
  have hpt := hP t (hpoly.1.trans hres)
  obtain ⟨K,⟨_,hp,_⟩,hcov⟩ := hpoly.2.2
  have hR : G.cost C.D r ≤ L+ρ := by linarith
  have hnear := hp.separate hs (hΛ t.2) hR hL
  apply hfar
  refine ⟨t,hpt,hpoly.2.1.trans hR,K,hnear,?_⟩
  intro p hp'
  by_contra! hpf
  have hsep (v) (hv : v ∈ G.active r) (y : A) (hy : y ∈ C.piece v) :
      ρ < dist p (Q.π y) := by
    obtain ⟨z,hz,l,hl⟩ := hcov v hv
    have hh := hpf _ hl
    rw [Q.periodic] at hh
    have h₁ := (Q.short y z).trans ((C.diam v z hz y hy).trans ((hD v).trans har))
    linarith [dist_triangle p (Q.π y) (Q.π z)]
  have hrest := C.protrusion_charge Q hc harm hp' hsep
  have heq := sum_sdiff (f:=C.D) hsub
  linarith [hpoly.2.1,hmin t hpt]

end Charts
end IsingCost
#print axioms IsingCost.Fits.separate
#print axioms IsingCost.Paired.separate
#print axioms IsingCost.Charts.buffer_gain
