import ConeRoute

/-! Push the old source equation through a vertex retraction. A deleted
edge is routed only inside the allowed footprint. Unused replacement
bonds can always be filled with the positive even state. -/
noncomputable section
open IsingCover FieldParity Finset
open scoped Classical
namespace ConeMass

variable {V E : Type} [Fintype E] {G : Graph V E}
  {T : Finset E} {f : V → V} {a : E → State} {O : E → Prop}

structure Routing (G : Graph V E) (a : E → State) (T : Finset E) (O : E → Prop)
    (f : V → V) : Prop where
  inside : ∀ e ∈ T, occupied a e →
    Path G (fun i => i ∈ T ∧ O i) (f (G.src e)) (f (G.dst e))
  fixed : ∀ e, e ∉ T → f (G.src e) = G.src e ∧ f (G.dst e) = G.dst e ∧
    (O e ↔ occupied a e)

omit [Fintype E] in
theorem Routing.paths (H : Routing G a T O f) (e : E) (he : occupied a e) :
    Path G O (f (G.src e)) (f (G.dst e)) := by
  by_cases h : e ∈ T
  · exact (H.inside e h he).mono (fun _ hi => hi.2)
  obtain ⟨hu,hv,hh⟩ := H.fixed e h
  rw [hu,hv]
  exact .step _ (hh.mpr he)

theorem Routing.redirect (H : Routing G a T O f) :
    ∃ d : E → State, SameOutside T a d ∧ occupied d = O ∧
      ∀ s : Spin V, condition G d s = condition G a (s ∘ f) := by
  let g := fun e (s : Spin V) =>
    if e ∈ T then phase (a e) (edgeBit G (s ∘ f) e) else 1
  have hroute (e : E) : Carries G (fun i => i ∈ T ∧ O i) (g e) := by
    by_cases h : e ∈ T
    · by_cases h₁ : a e = some true
      · have hp := (H.inside e h (show a e ≠ none by simp [h₁])).route
        simpa only [g,ite_eq_left h,h₁,phase,ite_true,edgeBit,Function.comp_apply,ε_xor] using hp
      simp only [g,ite_eq_left h,phase,ite_eq_right h₁]
      exact carries_one
    simp only [g,ite_eq_right h]
    exact carries_one
  obtain ⟨b,hb,he⟩ := Carries.prod (f:=g) univ (fun e _ => hroute e)
  let d := fun e => if e ∈ T then (if O e then some (b e) else none) else a e
  have hd : SameOutside T a d := fun e h => by simp [d,h]
  refine ⟨d,hd,?_,?_⟩
  · funext e
    by_cases h : e ∈ T
    · by_cases ho : O e <;> simp [occupied,d,h,ho]
    · exact propext ((show occupied d e ↔ occupied a e by simp [occupied,d,h]).trans (H.fixed e h).2.2.symm)
  intro s
  let u := fun e => if e ∈ T then (1:ℝ) else phase (a e) (edgeBit G s e)
  have hout : condition G d s = phi G b s * ∏ e, u e := by
    rw [condition,phi,←prod_mul_distrib]
    refine prod_congr rfl fun e _ => ?_
    by_cases h : e ∈ T
    · by_cases ho : O e
      · cases ht : b e <;> simp [d,h,ho,ht,u,phase,show ε false = 1 by rfl]
      · have hi := hb e (fun he => ho he.2)
        simp [d,h,ho,hi,u,phase,ε]
    · have hi := hb e (fun he => h he.1)
      simp [d,h,hi,u,ε]
  rw [hout,he]
  dsimp only
  rw [←prod_mul_distrib,condition]
  refine prod_congr rfl fun e _ => ?_
  by_cases h : e ∈ T
  · simp [g,u,h]
  · obtain ⟨ha,hb,_⟩ := H.fixed e h
    simp [g,u,h,edgeBit,ha,hb]

structure Valid (G : Graph V E) (A : Finset V) (x : Mark V E) : Prop where
  marks : A ⊆ x.1
  contained : ∀ e, occupied x.2 e → G.src e ∈ x.1 ∧ G.dst e ∈ x.1
  connected : ∀ v ∈ x.1, ∀ w ∈ x.1, Path G (occupied x.2) v w
  source : ∀ s, condition G x.2 s = FieldParity.source A s

variable {A D : Finset V} {x : Mark V E}

theorem Valid.replace (H : Valid G A x) (R : Routing G x.2 T O f)
    (ha : ∀ v ∈ A, f v = v) (hin : ∀ v ∈ x.1, f v ∈ D)
    (hc : ∀ e, O e → G.src e ∈ D ∧ G.dst e ∈ D)
    (hout : ∀ v ∈ D, ∃ w ∈ x.1, Path G O v (f w)) :
    ∃ d : E → State, SameOutside T x.2 d ∧ Valid G A (D,d) := by
  obtain ⟨d,he,hd,hb⟩ := R.redirect
  refine ⟨d,he,?_,?_,?_,?_⟩
  · exact fun v hv => (ha v hv) ▸ hin v (H.marks hv)
  · exact hd.symm ▸ hc
  · intro v hv u hu
    obtain ⟨v',hv',h₁⟩ := hout v hv
    obtain ⟨u',hu',h₂⟩ := hout u hu
    exact hd.symm ▸ h₁.trans (((H.connected _ hv' _ hu').map R.paths).trans h₂.symm)
  · intro s
    change condition G d s = _
    rw [hb,H.source]
    exact prod_congr rfl fun v hv => by rw [Function.comp_apply,ha v hv]

end ConeMass
#print axioms ConeMass.Routing.redirect
#print axioms ConeMass.Valid.replace
