import ConeProjection

/-! Wide cones at a positive fraction of the narrow anchor levels.
The argument uses both orientations of the same rank estimate. -/
noncomputable section
open Finset IsingCover
open scoped Classical
namespace ConeMass.Chart
open Rise

variable {V E P : Type} [MetricSpace P] {H : Chart V P} {R : ℝ}
  {z w v u : V} {F : V → ℤ} {I D : Finset V} {G : Graph V E} {M : ℕ}

def Lip (H : Chart V P) (G : Graph V E) :=
  ∀ e, dist (H.xy (G.src e)) (H.xy (G.dst e)) ≤ 1

theorem clipped (hc : H.Choice R D I) (hz : z ∈ I)
    (hw : w ∈ I ∨ ∀ a ∈ D, F a ≤ F w)
    (hf : ∀ i j, |H.height i - H.height j| = |F i - F j|)
    (hzw : F z ≤ F w) (hu : u ∈ D) (hv : |F u-F v| ≤ 1) (hne : clip F z w u ≠ clip F z w v) :
    dist (H.xy (clip F z w u)) (H.xy u) ≤ R := by
  by_cases hl : F u ≤ F z
  · have hv' : ¬ F v ≤ F z := by
      intro h
      exact hne (by simp [clip,hl,h])
    rw [clip,ite_eq_left hl]
    apply (hc.size z hz).2 u hu
    rw [band_mem,hf]
    rw [abs_le] at hv ⊢
    omega
  by_cases hh : F w < F u
  · have hw' := hw.resolve_right (fun h => hh.not_ge (h u hu))
    have hv' : ¬ F w < F v ∨ F v ≤ F z := by
      by_contra! h
      exact hne (by simp [clip,hl,hh,h.1,h.2.not_ge])
    rw [clip,ite_eq_right hl,ite_eq_left hh]
    apply (hc.size w hw').2 u hu
    rw [band_mem,hf]
    rw [abs_le] at hv ⊢
    omega
  simpa [clip,hl,hh] using hc.radius

variable [Fintype E] {x : Mark V E} {A : Finset V}

theorem side (hc : H.Choice R x.1 I) (hg : H.Adjacent G) (hl : H.Lip G) (hx : Valid G A x)
    (hf : ∀ i j, |H.height i - H.height j| = |F i - F j|)
    (hi : Set.InjOn F I)
    (hz : z ∈ I) (hv : v ∈ x.1) (hu : F z < F v)
    (hm : ¬ Bad x.1 (rank F I) M (rank F I z)) :
    dist (H.xy z) (H.xy v) ≤ ((M+2:ℝ)*(2*R+1))*H.dh z v := by
  obtain ⟨w,hw,hw',ht⟩ := ceiling hv I F
  let g := fun i => dist (H.xy z) (H.xy i)
  let f := g ∘ clip F z w
  have hp : 0 ≤ R := hc.radius
  have hs (e) (he : occupied x.2 e) :
      |f (G.src e)-f (G.dst e)| ≤ 2*R+1 := by
    obtain ⟨ha,hb⟩ := hx.contained _ he
    by_cases h : clip F z w (G.src e) = clip F z w (G.dst e)
    · simp [f,h]; linarith
    have h₀ := hg e
    rw [hf] at h₀
    have h₁ := clipped hc hz ht hf (hu.le.trans hw) ha (by rw [abs_sub_comm]; exact h₀) h
    have h₂ := clipped hc hz ht hf (hu.le.trans hw) hb h₀ (Ne.symm h)
    dsimp only [f,g,Function.comp_apply]
    rw [dist_comm (H.xy z),dist_comm (H.xy z)]
    refine (abs_dist_sub_le _ _ _).trans ?_
    rw [dist_comm (H.xy (clip F z w (G.src e))) (H.xy (clip F z w (G.dst e)))]
    exact (dist_triangle _ (H.xy (G.dst e)) _).trans
      ((add_le_add h₂ ((dist_triangle _ (H.xy (G.src e)) _).trans
        (add_le_add ((dist_comm _ _).trans_le (hl e)) ((dist_comm _ _).trans_le h₁)))).trans_eq
        (by ring))
  have hz' : f z = 0 := by simp [f,clip,g]
  have hv' : f v = dist (H.xy z) (H.xy v) := by simp [f,clip,g,hu.not_ge,hw.not_gt]
  have h := distinct hx f (by linarith) hs z (hc.sites hz) hz' v hv
  rw [hv'] at h
  have hd := distance hi hu.le
  have he : H.dh z v = (F v : ℝ) - F z := by
    rw [dh]
    exact_mod_cast (hf v z).trans (abs_of_pos (sub_pos.mpr hu))
  have h₁ : 1 ≤ (F v:ℝ) - F z := by exact_mod_cast (show 1 ≤ F v - F z by omega)
  have hj := strict hz hu
  have hcount : (slab x.1 (rank F I) (rank F I z) (rank F I v)).card ≤
      M * (rank F I v - rank F I z) := le_of_not_gt (fun h => hm ⟨_,hj,h⟩)
  have hb : ((x.1.image f).card:ℝ) ≤ M*(((rank F I v - rank F I z):ℕ):ℝ)+2 := by
    exact_mod_cast ((clip_values hz hw' g x.1).trans (Nat.add_le_add_right hcount 2))
  rw [he,mul_right_comm]
  exact h.trans (mul_le_mul_of_nonneg_right
    (by linarith only [hb,h₁,mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg (α:=ℝ) M)])
    (by positivity))

def keep (H : Chart V P) (I D : Finset V) (M : ℕ) :=
  I \ (bad H.height I D M ∪ bad (fun z => -H.height z) I D M)

omit [Fintype E] in
theorem rank_inj (hc : H.Choice R D I) : Set.InjOn H.height I := by
  intro z hz v hv he
  exact hc.spacing z hz v hv _ (H.middle z) (by rw [he]; exact H.middle _)

omit [Fintype E] in
theorem keep_count (hc : H.Choice R D I) (hb : 4 * D.card ≤ M * I.card) (hm : 0 < M) :
    I.card ≤ 2 * (H.keep I D M).card := by
  have hi := rank_inj hc
  have hj : Set.InjOn (fun z => -H.height z) I := by
    intro z hz v hv he
    exact hi hz hv (neg_injective he)
  let S := bad H.height I D M ∪ bad (fun z => -H.height z) I D M
  have ha : M*S.card ≤ D.card + D.card := by
    refine (Nat.mul_le_mul_left M (card_union_le _ _)).trans ?_
    rw [Nat.mul_add]
    exact Nat.add_le_add (bad_card hi _ _) (bad_card hj _ _)
  have ht : I.card ≤ (H.keep I D M).card + S.card := by
    have hu : I ⊆ H.keep I D M ∪ S := fun i hi => by
      by_cases h : i ∈ S
      · exact mem_union_right _ h
      exact mem_union_left _ (mem_sdiff.mpr ⟨hi,h⟩)
    exact (card_le_card hu).trans (card_union_le _ _)
  apply Nat.le_of_mul_le_mul_left _ hm
  rw [mul_left_comm M 2]
  have hh := Nat.mul_le_mul_left M ht
  rw [Nat.mul_add] at hh
  omega

theorem almost (hc : H.Choice R x.1 I) (hg : H.Adjacent G) (hl : H.Lip G) (hx : Valid G A x)
    (hz : z ∈ H.keep I x.1 M) : H.near x.1 ((M+2:ℝ)*(2*R+1)) z := by
  obtain ⟨hz,hn⟩ := mem_sdiff.mp hz
  have hb := not_or.mp (fun h => hn (mem_union.mpr h))
  intro v hv he
  rcases lt_or_gt_of_ne he with h|h
  · apply side (F:=fun i => -H.height i) hc hg hl hx _ _ hz hv (neg_lt_neg h)
    · exact fun hm => hb.2 (mem_filter.mpr ⟨hz,hm⟩)
    · intro i j
      rw [neg_sub_neg,abs_sub_comm]
    exact fun _ hu _ hw he => rank_inj hc hu hw (neg_injective he)
  · exact side hc hg hl hx (fun _ _ => rfl) (rank_inj hc) hz hv h
      (fun hm => hb.1 (mem_filter.mpr ⟨hz,hm⟩))

end ConeMass.Chart
#print axioms ConeMass.Chart.keep_count
#print axioms ConeMass.Chart.almost
