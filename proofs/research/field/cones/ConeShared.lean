import ConeProduct

/-! Iterating the deletion identity and charging through a prescribed
port. The lower field bound is required only on the chosen component. -/
noncomputable section
open Finset IsingCover FieldParity FieldParity.Local Real
open scoped Classical
namespace ConeMass
variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
  (G : Graph V E) {M : Finset V} {u : V} {h : ℝ}

theorem local_tail (hk : ∀ e, 0 ≤ G.K e) (hp : 0 ≤ h) (hh : ∀ v, 0 ≤ G.h v)
    (s : ℕ) (P : Mark V E → Prop) (hu : ∀ x, Valid G M x → P x → u ∈ x.1)
    (hs : ∀ x, P x → s ≤ x.1.card)
    (hf : ∀ x, P x → ∀ v ∈ x.1, h ≤ G.h v) :
    Chart.mass G M P ≤ 2 / (1 + cosh (2*h)^s) := by
  rw [disintegrate_at G P hu]
  let R := fun z => event G M u z ∧ P (recoverMark G u z)
  have he (z) (hz : R z) := hz.1.2.1
  have hL (z) (hz : R z) : cosh (2*h)^s ≤ ∏ v ∈ block G z u, cosh (2*G.h v) := by
    refine (pow_le_pow_right₀ (one_le_cosh _) (hs _ hz.2)).trans ?_
    change cosh (2*h)^(block G z u).card ≤ _
    rw [←prod_const]
    apply prod_le_prod₀ (fun _ _ => (cosh_pos _).le)
    intro v hv
    exact cosh_strictMonoOn.monotoneOn (by rw [Set.mem_Ici]; linarith)
      (by rw [Set.mem_Ici]; linarith [hh v]) (by linarith [hf _ hz.2 v hv])
  have hx (z) (hz : R z) : pinned G M ∅ z := by
    have h : signs M ∅ = source M := by ext; simp [signs,source]
    exact ⟨h.symm ▸ hz.1.1,by simp [Pass,base_flux,source]⟩
  have hr := charging G hk hh u R (pinned G M ∅) _ he hL
    (fun z hz => pinned_fill G z M ∅ u (he z hz) (hx z hz))
  rw [pinned_sum,show spinSum G ∅ = G.Z by simp [spinSum,monomial,Graph.Z]] at hr
  have hz := G.Z_pos
  have ht := cosh_pos (2*h)
  rw [div_le_div_iff₀ (by positivity) (by positivity),mul_comm _ (1+_)]
  refine le_trans ?_ (hr.trans ?_)
  · apply le_of_eq
    apply congrArg (fun v : ℝ => (1 + cosh (2*h)^s)*v)
    refine sum_congr ?_ (fun _ _ => rfl)
    ext z
    simp only [mem_filter,R]
  rw [sq]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    ((le_abs_self _).trans (sum_bound G M)) hz.le) (by norm_num)

omit [Fintype E] [Fintype V] in
theorem twice (D U : Finset V) :
    cutGraph (cutGraph G D) U = cutGraph G (D ∪ U) := by
  unfold cutGraph
  congr 1
  · funext e
    simp only [masked,mem_union,decide_eq_true_eq]
    split_ifs <;> grind
  funext v
  simp only [mem_union]
  split_ifs <;> grind

theorem chain (D U : Finset V) :
    tau G (D ∪ U) = tau G D * tau (cutGraph G D) U := by
  rw [tau,tau,tau,←cut_eq,←cut_eq,←cut_eq,twice]
  have h := (cutGraph G D).Z_pos
  have h' := G.Z_pos
  field_simp

theorem shared {x : Mark V E} (hx : Valid G M x) {D : Finset V} (hd : Disjoint D x.1) :
    internal x.1.card (raw G x) * tau G (D ∪ x.1)^2 =
      tau G D^2 * weight (cutGraph G D) x := by
  have hr : raw (cutGraph G D) x = raw G x := by
    apply prod_congr rfl
    intro e _
    by_cases he : x.2 e = none
    · simp [he,c]
    obtain ⟨ha,hb⟩ := hx.contained _ he
    have h : ¬ masked G D e := by
      simp [masked,disjoint_left.mp hd.symm ha,disjoint_left.mp hd.symm hb]
    simp [cutGraph,h]
  rw [weight,hr,chain]
  ring

theorem through (hk : ∀ e, 0 ≤ G.K e) (hp : 0 ≤ h) (hh : ∀ v, h ≤ G.h v)
    (D : Finset V) (M : Finset V) (u : V) (s : ℕ) :
    (∑ x : Mark V E with Valid G M x ∧ Disjoint D x.1 ∧ u ∈ x.1 ∧ s ≤ x.1.card,
      internal x.1.card (raw G x) * tau G (D ∪ x.1)^2) ≤
    tau G D^2 * (2/(1+cosh (2*h)^s)) := by
  let P := fun x : Mark V E => Disjoint D x.1 ∧ u ∈ x.1 ∧ s ≤ x.1.card
  have hK (e) : 0 ≤ (cutGraph G D).K e := by
    unfold cutGraph
    dsimp only
    split <;> first | exact hk _ | exact le_rfl
  have hH (v) : 0 ≤ (cutGraph G D).h v := by
    unfold cutGraph
    dsimp only
    split <;> first | exact hp.trans (hh _) | exact le_rfl
  have hr := local_tail (cutGraph G D) (M:=M) (u:=u) hK hp hH s P
    (fun _ _ h => h.2.1) (fun _ h => h.2.2) (fun _ h v hv => by
      simpa [cutGraph,disjoint_left.mp h.1.symm hv] using hh v)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hr (sq_nonneg _))
  unfold Chart.mass
  rw [mul_sum]
  have hv (x : Mark V E) : Valid G M x ↔ Valid (cutGraph G D) M x := by
    have h (H K : Graph V E) (hs : H.src = K.src) (ht : H.dst = K.dst)
        (hx : Valid H M x) : Valid K M x := by
      refine ⟨hx.marks,fun e he => by rw [←hs,←ht]; exact hx.contained _ he,?_,?_⟩
      · intro a ha b hb
        have p := hx.connected _ ha _ hb
        clear ha hb
        induction p with
        | refl => exact .refl _
        | step e he => rw [hs,ht]; exact .step e he
        | trans _ _ h₁ h₂ => exact h₁.trans h₂
        | symm _ ih => exact ih.symm
      intro t
      simpa only [condition,edgeBit,hs,ht] using hx.source t
    exact ⟨h _ _ rfl rfl,h _ _ rfl rfl⟩
  apply le_of_eq
  apply sum_congr
  · ext x
    simp [P,hv]
  intro x hx
  simp only [mem_filter] at hx
  exact shared G ((hv x).mpr hx.2.1) hx.2.2.1

end ConeMass
#print axioms ConeMass.local_tail
#print axioms ConeMass.chain
#print axioms ConeMass.shared
#print axioms ConeMass.through
