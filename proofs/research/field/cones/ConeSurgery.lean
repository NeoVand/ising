import ConeCount

/-! Suppression after simultaneous modifications with a bounded footprint.
The exponential constant is independent of section width and volume. -/
noncomputable section
open Finset IsingCover Real
open scoped Classical
namespace ConeMass

variable {V E P : Type} [MetricSpace P] [Fintype V] [Fintype E] [DecidableEq V]
  {G : Graph V E} {H : Chart V P} {U W : Finset (Mark V E)}
  {S : V → Finset V} {T : V → Finset E} {B R A : ℝ} {b q r : ℕ}

theorem footprints {α β : Type} [DecidableEq α] (S : α → Finset α) (T : α → Finset β)
    (h : ∀ z, (S z).card+(T z).card ≤ r) (I : Finset α) :
    (I.biUnion S).card + (I.biUnion T).card ≤ r*I.card := by
  refine (Nat.add_le_add card_biUnion_le card_biUnion_le).trans ?_
  rw [←sum_add_distrib]
  exact (sum_le_sum fun i _ => h i).trans_eq (by simp [mul_comm])

omit [MetricSpace P] in
theorem inverse {y : Mark V E} {I : Finset V} (hA : 1 ≤ A)
    (hk : ∀ e, 0 ≤ G.K e) (hh : ∀ z, (S z).card + (T z).card ≤ r)
    (hl : ∀ x ∈ U, Local G (I.biUnion S) (I.biUnion T) x y)
    (hw : ∀ s t x y, Local G s t x y → weight G x ≤ A^(s.card+t.card)*weight G y) :
    ∑ x ∈ U, weight G x ≤ ((3*A)^r)^I.card * weight G y := by
  have hy := weight_nonneg G hk y
  have h₃ : 1 ≤ 3*A := by linarith
  have h₀ : 0 ≤ A := by linarith
  refine (sum_le_sum fun x hx => hw _ _ _ _ (hl x hx)).trans ?_
  rw [sum_const,nsmul_eq_mul,←mul_assoc,←pow_mul]
  apply mul_le_mul_of_nonneg_right _ hy
  refine le_trans ?_ (pow_le_pow_right₀ h₃ (footprints S T hh I))
  rw [mul_pow]
  have h₄ : (U.card:ℝ) ≤ (3:ℝ)^((I.biUnion S).card+(I.biUnion T).card) := by
    exact_mod_cast count_preimages hl
  exact mul_le_mul_of_nonneg_right h₄ (pow_nonneg h₀ _)

theorem surgery (hA : 1 ≤ A) (hk : ∀ e, 0 ≤ G.K e) (hr : 0 ≤ R)
    (hh : ∀ z, (S z).card + (T z).card ≤ r)
    (hw : ∀ s t x y, Local G s t x y → weight G x ≤ A^(s.card+t.card)*weight G y)
    (hq : 32*(3*A)^r ≤ (q:ℝ))
    (good : Mark V E → Finset V)
    (hs : ∀ x ∈ U, q*b ≤ (good x).card)
    (hn : ∀ x ∈ U, ∀ z ∈ good x, H.near x.1 B z)
    (hbad : ∀ x ∈ U, (H.CP x.1 (B+4*R)).card ≤ b)
    (move : ∀ x ∈ U, ∀ I ∈ (good x).powersetCard b,
      ∃ y ∈ W, H.Change x.1 y.1 I R ∧ Local G (I.biUnion S) (I.biUnion T) x y) :
    (∑ x ∈ U, weight G x) ≤ (1/2:ℝ)^b * ∑ y ∈ W, weight G y := by
  have h₀ : 1 ≤ (3*A)^r := one_le_pow₀ (by linarith)
  have hp : 1 ≤ q := by exact_mod_cast (show 1 ≤ (q:ℝ) by linarith)
  let cp := fun y : Mark V E => H.CP y.1 (B+2*R)
  let F := fun x y I => I ⊆ cp y ∧ (cp y).card ≤ 4*b ∧ Local G (I.biUnion S) (I.biUnion T) x y
  have cover (x) (hx : x ∈ U) (I) (hi : I ∈ (good x).powersetCard b) :
      ∃ y ∈ W, F x y I := by
    obtain ⟨y,hy,hc,hl⟩ := move x hx I hi
    obtain ⟨hsub,he⟩ := mem_powersetCard.mp hi
    refine ⟨y,hy,hc.selected hr (fun z hz => hn x hx z (hsub hz)),?_,hl⟩
    have ht := hc.count hr (B+2*R)
    rw [show B+2*R+2*R = B+4*R by ring,he] at ht
    exact ht.trans ((Nat.add_le_add_right (hbad x hx) _).trans_eq (by omega))
  have he := many_images U W (weight G) (weight_nonneg G hk) good cp F hp
    (zero_le_one.trans h₀) hs cover (fun _ _ _ _ _ hf => ⟨hf.1,hf.2.1⟩)
    (fun y _ I hi => by
      rw [←hi]
      exact inverse hA hk hh (fun x hx => (@mem_filter _ (fun x => F x y I) (fun _ => Classical.propDecidable _) _ _ |>.mp hx).2.2.2) hw)
  apply le_of_mul_le_mul_left _ (pow_pos (by exact_mod_cast hp : (0:ℝ) < q) b)
  rw [←mul_assoc,←mul_pow]
  exact he.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by linarith) (by linarith) _)
    (sum_nonneg fun _ _ => weight_nonneg G hk _))

theorem floor_decay {k N : ℕ} (hN : 0 < N) (hk : 2*N ≤ k) :
    (1/2:ℝ)^(k/N) ≤ exp (-(log 2 / (2*N)) * k) := by
  have hp : 0 < (N:ℝ) := by exact_mod_cast hN
  have he : (k:ℝ) ≤ (↑(k/N):ℝ) * (2*N) := by
    exact_mod_cast (show k ≤ (k/N)*(2*N) by
      have ha := Nat.mod_lt k hN
      have hb := Nat.mod_add_div k N
      rw [mul_comm (k/N),mul_assoc]
      omega)
  rw [one_div,inv_pow,←exp_log (by positivity : 0 < (2:ℝ)^(k/N)),←exp_neg,log_pow]
  apply exp_le_exp.mpr
  rw [neg_mul,neg_le_neg_iff,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  exact (mul_le_mul_of_nonneg_left he (log_nonneg (by norm_num))).trans_eq (by ring)

end ConeMass
#print axioms ConeMass.inverse
#print axioms ConeMass.surgery
#print axioms ConeMass.floor_decay
