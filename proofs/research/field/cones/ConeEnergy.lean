import ConeMark

/-! Direct energy comparison for a bounded modification. No infinite
volume mixing or separately supplied estimate on the deletion ratio. -/
noncomputable section
open IsingCover FieldParity Finset Real
open scoped Classical
namespace ConeMass
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] {G : Graph V E}
  {S : Finset V} {T : Finset E} {x y : Mark V E} {C h k : ℝ}

theorem Local.zcut_le (H : Local G S T x y) (hc : Constants h k C)
    (hf : ∀ v, G.h v = h) (hk : ∀ e, G.K e = k) (s : Spin V) :
    zcut G x.1 s ≤ C^(S.card+T.card) * zcut G y.1 s := by
  unfold zcut
  rw [pow_add,mul_mul_mul_comm]
  have hv : 0 ≤ ∏ v, site (G.h v) (s v) (decide (v ∈ y.1)) :=
    prod_nonneg fun _ _ => (site_pos _ _ _).le
  have hC : 0 ≤ C := zero_le_one.trans hc.one
  apply mul_le_mul _ _ (prod_nonneg fun _ _ => (bond_pos _ _ _ _).le) (by positivity)
  · apply prod_local S (fun _ => (site_pos _ _ _).le)
    · intro v
      rw [hf]; exact hc.vertex _ _ _
    · intro v hv
      simp only [H.1 v hv]
  · apply prod_local T (fun _ => (bond_pos _ _ _ _).le)
    · intro e
      rw [hk]; exact hc.edge _ _ _ _
    · intro e he
      obtain ⟨ha,hb⟩ := H.2.2 e he
      by_cases h : G.src e ∈ y.1 ∨ G.dst e ∈ y.1 <;> simp [masked,H.1 _ ha,H.1 _ hb,h]

theorem Local.tau_le (H : Local G S T x y) (hc : Constants h k C)
    (hf : ∀ v, G.h v = h) (hk : ∀ e, G.K e = k) :
    tau G x.1 ≤ C^(S.card+T.card) * tau G y.1 := by
  rw [tau,tau,←mul_div_assoc,Finset.mul_sum]
  exact div_le_div_of_nonneg_right (sum_le_sum fun s _ => H.zcut_le hc hf hk s) G.Z_pos.le

omit [Fintype V] [DecidableEq V] in
theorem Local.raw_le (H : Local G S T x y) (hc : Constants h k C)
    (hk : ∀ e, G.K e = k) (hp : 0 ≤ k) :
    raw G x ≤ C^(S.card+T.card) * raw G y := by
  have hK (e) : 0 ≤ G.K e := by rw [hk]; exact hp
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ hc.one (Nat.le_add_left T.card S.card)) (raw_nonneg G hK y))
  unfold raw
  apply prod_local T (fun e => c_nonneg (hK e) _)
  · intro e
    rw [hk]; exact hc.state _ _
  · intro e he
    exact congrArg _ (H.2.1 _ he)

omit [Fintype V] [Fintype E] in
theorem Local.sites (H : Local G S T x y) : y.1.card ≤ S.card + T.card + x.1.card := by
  have hs : y.1 ⊆ S ∪ x.1 := by
    intro i hi
    by_cases hu : i ∈ S
    · exact mem_union_left _ hu
    · exact mem_union_right _ ((H.1 i hu).mpr hi)
  exact ((card_le_card hs).trans (card_union_le _ _)).trans (by omega)

theorem Local.weight_le (H : Local G S T x y) (hc : Constants h k C)
    (hf : ∀ v, G.h v = h) (hk : ∀ e, G.K e = k) (hp : 0 ≤ k) :
    weight G x ≤ (2*C^3)^(S.card+T.card) * weight G y := by
  let n := S.card+T.card
  have hK (e) : 0 ≤ G.K e := by rw [hk]; exact hp
  have hC : 0 ≤ C := zero_le_one.trans hc.one
  have hry := raw_nonneg G hK y
  have hty := tau_nonneg G y.1
  have h₁ : internal x.1.card (raw G x) ≤ (2^n*C^n)*internal y.1.card (raw G y) := by
    rw [internal,internal,←mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
    have h₂ : (2:ℝ)^y.1.card ≤ 2^n*2^x.1.card := by
      rw [←pow_add]
      exact pow_le_pow_right₀ (by norm_num) H.sites
    refine (mul_le_mul (mul_le_mul_of_nonneg_right (H.raw_le hc hk hp)
      (by norm_num : (0:ℝ) ≤ 2)) h₂ (by positivity) (by positivity)).trans_eq ?_
    unfold n
    ring
  have h₂ := pow_le_pow_left₀ (tau_nonneg G x.1) (H.tau_le hc hf hk) 2
  have h₃ : 0 ≤ internal y.1.card (raw G y) := by unfold internal; positivity
  rw [weight,weight]
  refine (mul_le_mul h₁ h₂ (sq_nonneg _) (by positivity)).trans_eq ?_
  rw [mul_pow (2:ℝ),←pow_mul,mul_comm (3:ℕ),pow_mul]
  unfold n
  ring

theorem uniform_weight (h : ℝ) {k : ℝ} (hk : 0 < k) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
      (G : Graph V E), (∀ v, G.h v = h) → (∀ e, G.K e = k) →
      ∀ S T x y, Local G S T x y → weight G x ≤ A^(S.card+T.card) * weight G y := by
  obtain ⟨C,hC⟩ := constant_exists h hk
  exact ⟨2*C^3,one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ hC.one),
    fun _ hv he _ _ _ _ H => H.weight_le hC hv he hk.le⟩

end ConeMass
#print axioms ConeMass.Local.tau_le
#print axioms ConeMass.Local.weight_le
#print axioms ConeMass.uniform_weight
