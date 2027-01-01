import ConeAlmost

/-! Finite-volume cone extraction from narrow levels. The input no
longer carries surgery maps, parity routings, preimage bounds, good
anchors, energy estimates or an aperture. -/
noncomputable section
open Finset IsingCover Real
open scoped Classical
namespace ConeMass.Chart

variable {V E P : Type} [MetricSpace P] [Fintype E] [Fintype V] [DecidableEq V]
  {G : Graph V E} {A : Finset V} {H : Chart V P} {R : ℝ} {x : Mark V E}
  {C L M k N q r : ℕ} {J h : ℝ}

structure Anchors (H : Chart V P) (G : Graph V E) (A D I : Finset V) (R : ℝ)
    (L k : ℕ) : Prop where
  choice : H.Choice R D I
  count : k ≤ L*I.card
  faces : ∀ z ∈ I, H.connected R G z
  away : ∀ v ∈ A, ¬ H.erased I v

def many (H : Chart V P) (G : Graph V E) (A D : Finset V) (R : ℝ) (L k : ℕ) :=
  ∃ I, H.Anchors G A D I R L k

def aperture (M : ℕ) (R : ℝ) := ((M+2:ℝ)*(2*R+1))+4*R

omit [Fintype E] [Fintype V] [DecidableEq V] in
theorem enough {I : Finset V} (hi : H.Anchors G A x.1 I R L k) (hL : 0 < L)
    (hs : x.1.card ≤ C*k) (hm : 4*C*L < M) (q : ℕ) :
    q*(k/(2*L*q)) ≤ (H.keep I x.1 M).card := by
  have hb : 4*x.1.card ≤ M*I.card := by
    refine (Nat.mul_le_mul_left 4 (hs.trans (Nat.mul_le_mul_left C hi.count))).trans ?_
    rw [←Nat.mul_assoc,←Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ hm.le
  have he := keep_count hi.choice hb (by omega)
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < 2*L)
  rw [←Nat.mul_assoc]
  refine (Nat.mul_div_le _ _).trans (hi.count.trans ?_)
  exact (Nat.mul_le_mul_left L he).trans_eq (by ring)

omit [Fintype V] [Fintype E] [DecidableEq V] [MetricSpace P] in
theorem keep_sub (D I : Finset V) : H.keep I D M ⊆ I := sdiff_subset

theorem retained (hg : H.Adjacent G) (hl : H.Lip G) (hr : 0 ≤ R)
    (hk : ∀ e, 0 ≤ G.K e) (hL : 0 < L) (hm : 4*C*L < M)
    (hh : ∀ z, (H.zone R z).card + (H.touch R G z).card ≤ r)
    {u : ℝ} (hu : 1 ≤ u) (hq : 32 * (3*u)^r ≤ (q:ℝ))
    (hw : ∀ s t x y, Local G s t x y → weight G x ≤ u^(s.card+t.card)*weight G y)
    (U : Finset (Mark V E))
    (hv : ∀ x ∈ U, Valid G A x) (hs : ∀ x ∈ U, x.1.card ≤ C*k)
    (hi : ∀ x ∈ U, H.many G A x.1 R L k)
    (hb : ∀ x ∈ U, (H.CP x.1 (aperture M R)).card ≤ k/(2*L*q)) :
    (∑ x ∈ U, weight G x) ≤ (1/2:ℝ)^(k/(2*L*q)) *
      ∑ y : Mark V E with Valid G A y, weight G y := by
  choose! I hI using (show ∀ x ∈ U, ∃ I, H.Anchors G A x.1 I R L k from hi)
  let good := fun x : Mark V E => H.keep (I x) x.1 M
  apply surgery hu hk hr hh hw hq good
    (fun x hx => enough (hI x hx) hL (hs x hx) hm q)
    (fun x hx _ hz => almost (hI x hx).choice hg hl (hv x hx) hz) hb
  intro x hx S hS
  have hu : S ⊆ I x := ((mem_powersetCard.mp hS).1.trans (keep_sub _ _))
  have hi := hI x hx
  have hc : H.Choice R x.1 S := ⟨hr,
    fun _ h₀ _ h₁ => hi.choice.spacing _ (hu h₀) _ (hu h₁),
    hu.trans hi.choice.sites,fun _ h => hi.choice.size _ (hu h)⟩
  have ha (v) (h : v ∈ A) : ¬ H.erased S v := by
    rintro ⟨z,hz,he⟩
    exact hi.away v h ⟨z,hu hz,he⟩
  obtain ⟨y,hy,hc,hl⟩ := stitch hg hc (fun _ hz => hi.faces _ (hu hz)) (hv x hx) ha
  exact ⟨y,mem_filter.mpr ⟨mem_univ _,hy⟩,hc,hl⟩

def mass (G : Graph V E) (A : Finset V) (f : Mark V E → Prop) :=
  ∑ x : Mark V E with Valid G A x ∧ f x, weight G x

def total (G : Graph V E) (A : Finset V) :=
  ∑ y : Mark V E with Valid G A y, weight G y

/-- Cost of two exceptional classes plus a quantitative surgery term. -/
theorem density (h : ℝ) (hJ : 0 < J) (C : ℕ) (hL : 0 < L) (r : ℕ) (hr : 0 ≤ R) :
    ∃ N : ℕ, 0 < N ∧ ∃ B : ℝ, 1 < B ∧
    ∀ {V E P : Type} [MetricSpace P] [Fintype E] [Fintype V] [DecidableEq V]
      (G : Graph V E) (H : Chart V P) (A : Finset V),
      H.Adjacent G → H.Lip G → (∀ e, G.K e = J) → (∀ v, G.h v = h) →
      (∀ z, (H.zone R z).card + (H.touch R G z).card ≤ r) →
      ∀ k : ℕ, 2*N ≤ k →
      mass G A (fun x => (H.CP x.1 B).card ≤ k/N) ≤
        mass G A (fun x => C*k < x.1.card) +
        mass G A (fun x => x.1.card ≤ C*k ∧ ¬ H.many G A x.1 R L k) +
        exp (-(log 2/(2*N))*k) * total G A := by
  obtain ⟨u,hu,hw⟩ := uniform_weight h hJ
  obtain ⟨q,hq⟩ := exists_nat_gt (32*(3*u)^r)
  have hp : 0 < u := by linarith
  have hq' : 0 < q := Nat.cast_pos.mp (lt_trans (by positivity) hq)
  let M := 4*C*L+1
  have hM : 4*C*L < M := Nat.lt_succ_self _
  have hB : 1 < aperture M R := by
    unfold aperture
    nlinarith [Nat.cast_nonneg (α:=ℝ) M]
  let N := 2*L*q
  have hN : 0 < N := by unfold N; positivity
  refine ⟨N,hN,aperture M R,hB,?_⟩
  intro V E P _ _ _ _ G H A hg hl hk hf hh k ht
  have hK (e) : 0 ≤ G.K e := (hk e).symm ▸ hJ.le
  let good := fun x : Mark V E =>
    (H.CP x.1 (aperture M R)).card ≤ k/N ∧ x.1.card ≤ C*k ∧ H.many G A x.1 R L k
  let U := univ.filter fun x => Valid G A x ∧ good x
  have hv (x) (hx : x ∈ U) : Valid G A x ∧ good x := (mem_filter.mp hx).2
  have he := retained hg hl hr hK hL hM hh hu hq.le (hw G hf hk) U
    (fun _ hx => (hv _ hx).1) (fun _ hx => (hv _ hx).2.2.1)
    (fun _ hx => (hv _ hx).2.2.2) (fun _ hx => (hv _ hx).2.1)
  have hu' : mass G A good = ∑ y ∈ U, weight G y := by
    unfold mass U
    apply sum_congr _ (fun _ _ => rfl)
    ext y
    simp
  have htail : mass G A good ≤ exp (-(log 2/(2*N))*k) * total G A := by
    rw [hu']
    exact he.trans (mul_le_mul_of_nonneg_right (floor_decay hN ht)
      (sum_nonneg fun y _ => weight_nonneg G hK y))
  refine le_trans ?_ (add_le_add le_rfl htail)
  unfold mass
  simp only [sum_filter,←sum_add_distrib]
  refine sum_le_sum fun x _ => ?_
  have h₀ := weight_nonneg G hK x
  unfold good
  split_ifs <;> first | linarith | grind

end ConeMass.Chart
#print axioms ConeMass.Chart.enough
#print axioms ConeMass.Chart.retained
#print axioms ConeMass.Chart.density
