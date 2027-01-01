import OpeningRates

/-! From the marked estimate to an event estimate. The outlier budget
on the right is only for events discarded *before* the repair, e.g.
large size or a failed slab test. -/
noncomputable section
open IsingCover IsingCover.Graph FieldParity Finset Real Filter IsingTower
open scoped Classical
namespace Opening

variable {V E X Y : Type} [Fintype V] [Fintype E] [DecidableEq V]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [PseudoMetricSpace Y]
  {κ D L ρ C m c : ℝ} {H n : ℕ} {Ω J : Type} [Fintype Ω]
  {R : J → Entry V E X Y κ D L ρ C m c H n} {S : Finset J}

def Entry.irregular (r : Entry V E X Y κ D L ρ C m c H n) :=
  bad r.G r.f r.p r.z r.d r.w r.u r.I n r.r r.γ r.B r.k r.cap

def event (μ : Ω → ℝ) (A : Ω → Prop) := ∑ x, μ x * (if A x then 1 else 0)

theorem charge_event (μ : Ω → ℝ) (out drop : Ω → Prop) (mark : J → StateOn E → Ω → Prop)
    (hμ : ∀ x, 0 ≤ μ x)
    (hex : ∀ x, out x → drop x ∨ ∃ i ∈ S, ∃ b ∈ (R i).irregular, mark i b x)
    (hm : ∀ i ∈ S, ∀ b ∈ (R i).I, event μ (mark i b) ≤ weight (R i).G κ (R i).τ (R i).u b) :
    event μ out ≤ event μ drop + ∑ i ∈ S, (R i).exceptional := by
  have hle : (∑ i ∈ S, ∑ b ∈ (R i).irregular, event μ (mark i b)) ≤
      ∑ i ∈ S, (R i).exceptional :=
    sum_le_sum fun i hi => sum_le_sum fun b hb => hm i hi b (mem_filter.mp hb).1
  apply le_trans _ (add_le_add le_rfl hle)
  unfold event
  simp_rw [sum_comm (t := (univ : Finset Ω))]
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro x _
  let T i b := μ x * (if mark i b x then 1 else 0)
  have ht (i b) : 0 ≤ T i b := mul_nonneg (hμ x) (by split <;> simp)
  have hw (i) : 0 ≤ ∑ b ∈ (R i).irregular, T i b := sum_nonneg fun _ _ => ht _ _
  have hd : 0 ≤ μ x * (if drop x then 1 else 0) := mul_nonneg (hμ x) (by split <;> simp)
  by_cases ho : out x
  · rw [ite_eq_left ho,mul_one]
    rcases hex x ho with hx|⟨i,hi,b,hb,hm⟩
    · rw [ite_eq_left hx,mul_one]
      exact le_add_of_nonneg_right (sum_nonneg fun i _ => hw i)
    · apply le_add_of_nonneg_left hd |>.trans' _
      have h₁ := single_le_sum (f := T i) (fun b _ => ht i b) hb
      have h₂ := single_le_sum (f := fun j => ∑ b ∈ (R j).irregular, T j b)
        (fun j _ => hw j) hi
      rw [show T i b = μ x by simp [T,hm]] at h₁
      exact h₁.trans h₂
  · rw [ite_eq_right ho,mul_zero]
    exact add_nonneg hd (sum_nonneg fun i _ => hw i)

theorem aggregate {α : ℝ} (hk : 0 < κ) (hL : 1 ≤ L) (hC : 0 ≤ C)
    (hgap : m+α < m+c-surcharge κ L ρ H) (M : ℝ) (j : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ {V E X Y J : Type} [Fintype V] [Fintype E] [DecidableEq V]
      [NormedAddCommGroup X] [NormedSpace ℝ X] [PseudoMetricSpace Y],
      ∀ (S : Finset J) (R : J → Entry V E X Y κ D L ρ C m c H n),
      (S.card:ℝ) ≤ M*(n:ℝ)^j →
      (∑ i ∈ S, (R i).exceptional) ≤ scale (m+α) n := by
  filter_upwards [absorb (C := M * prefactor κ D C m c H) hgap j] with n he
  intro V E X Y J _ _ _ _ _ _ S R hs
  have hp : 0 ≤ price κ := zero_le_one.trans (price_ge hk)
  have hn : 0 ≤ prefactor κ D C m c H * scale (m+c-surcharge κ L ρ H) n := by
    unfold prefactor scale
    positivity
  apply (sum_le_sum (s := S) (fun i _ => (R i).exponential hk hL hC)).trans
  rw [sum_const,nsmul_eq_mul]
  apply (mul_le_mul_of_nonneg_right hs hn).trans
  exact (le_of_eq (by ring)).trans he

end Opening
#print axioms Opening.charge_event
#print axioms Opening.aggregate
