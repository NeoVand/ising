import OpeningRare

/-! Expected counts can exceed one. No independence or disjointness
assumption is made about the different marks of the same state. -/
noncomputable section
open IsingCover IsingCover.Graph FieldParity Finset Real Filter IsingTower
open scoped Classical
namespace Opening

variable {V E X Y : Type} [Fintype V] [Fintype E] [DecidableEq V]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [PseudoMetricSpace Y]
  {κ D L ρ C m c : ℝ} {H n : ℕ} {Ω J : Type} [Fintype Ω]
  {R : J → Entry V E X Y κ D L ρ C m c H n} {S : Finset J}

def tally (S : Finset J) (R : J → Entry V E X Y κ D L ρ C m c H n)
    (mark : J → StateOn E → Ω → Prop) (x : Ω) : ℝ :=
  ∑ i ∈ S, ∑ b ∈ (R i).irregular, if mark i b x then 1 else 0

def mean (μ count : Ω → ℝ) := ∑ x, μ x * count x

theorem charge_count (μ out drop : Ω → ℝ) (mark : J → StateOn E → Ω → Prop)
    (hμ : ∀ x, 0 ≤ μ x)
    (hex : ∀ x, out x ≤ drop x + tally S R mark x)
    (hm : ∀ i ∈ S, ∀ b ∈ (R i).I, event μ (mark i b) ≤ weight (R i).G κ (R i).τ (R i).u b) :
    mean μ out ≤ mean μ drop + ∑ i ∈ S, (R i).exceptional := by
  have hle : (∑ i ∈ S, ∑ b ∈ (R i).irregular, event μ (mark i b)) ≤
      ∑ i ∈ S, (R i).exceptional :=
    sum_le_sum fun i hi => sum_le_sum fun b hb => hm i hi b (mem_filter.mp hb).1
  apply le_trans _ (add_le_add le_rfl hle)
  unfold mean event
  simp_rw [sum_comm (t := (univ : Finset Ω))]
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro x _
  have he := mul_le_mul_of_nonneg_left (hex x) (hμ x)
  simpa only [tally,mul_add,mul_sum] using he

theorem expected_rare {α : ℝ} (hk : 0 < κ) (hL : 1 ≤ L) (hC : 0 ≤ C)
    (hgap : m+α < m+c-surcharge κ L ρ H) (M : ℝ) (j : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ {V E X Y J Ω : Type} [Fintype V] [Fintype E] [DecidableEq V]
      [NormedAddCommGroup X] [NormedSpace ℝ X] [PseudoMetricSpace Y] [Fintype Ω],
      ∀ (S : Finset J) (R : J → Entry V E X Y κ D L ρ C m c H n)
      (μ out drop : Ω → ℝ) (mark : J → StateOn E → Ω → Prop),
      (S.card:ℝ) ≤ M*(n:ℝ)^j → (∀ x, 0 ≤ μ x) →
      (∀ x, out x ≤ drop x + tally S R mark x) →
      (∀ i ∈ S, ∀ b ∈ (R i).I, event μ (mark i b) ≤ weight (R i).G κ (R i).τ (R i).u b) →
      mean μ drop ≤ scale (m+α) n →
      mean μ out ≤ 2 * scale (m+α) n := by
  filter_upwards [aggregate (D := D) hk hL hC hgap M j] with n he
  intro V E X Y J Ω _ _ _ _ _ _ _ S R μ out drop mark hs hμ hex hm hd
  rw [two_mul]
  exact (charge_count μ out drop mark hμ hex hm).trans (add_le_add hd (he S R hs))

end Opening
#print axioms Opening.charge_count
#print axioms Opening.expected_rare
