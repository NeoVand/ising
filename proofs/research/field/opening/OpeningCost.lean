import OpeningMarked
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-! Exact cost of the three-state changes and vertex normalization.
The deletion factors for the two graphs may be different. -/
noncomputable section
open IsingCover IsingCover.Graph FieldParity Finset Real
open scoped Classical
namespace Opening
variable {V E : Type*} {κ : ℝ}

def high (κ : ℝ) := max 1 (max (cosh (2*κ)-1) (sinh (2*κ)))
def low (κ : ℝ) := min 1 (min (cosh (2*κ)-1) (sinh (2*κ)))
def price (κ : ℝ) := high κ / low κ

theorem low_pos (hk : 0 < κ) : 0 < low κ :=
  lt_min zero_lt_one (lt_min (sub_pos.mpr (one_lt_cosh.mpr (by positivity)))
    (sinh_pos_iff.mpr (by positivity)))

theorem range_cost (κ : ℝ) (s : State) : low κ ≤ c κ s ∧ c κ s ≤ high κ := by
  rcases s with _|(_|_) <;> simp [low,high,c]

theorem price_ge (hk : 0 < κ) : 1 ≤ price κ := by
  exact (one_le_div (low_pos hk)).mpr ((range_cost κ none).1.trans (range_cost κ none).2)

theorem state_cost (hk : 0 < κ) (s t : State) : c κ s ≤ price κ * c κ t := by
  refine (range_cost κ s).2.trans ?_
  have he : price κ * low κ = high κ := div_mul_cancel₀ _ (low_pos hk).ne'
  exact he.ge.trans (mul_le_mul_of_nonneg_left (range_cost κ t).1
    (zero_le_one.trans (price_ge hk)))

variable [Fintype E]

def bonds (κ : ℝ) (b : StateOn E) := ∏ e, c κ (b e)

theorem bonds_nonneg (hk : 0 < κ) (b : StateOn E) : 0 ≤ bonds κ b :=
  prod_nonneg (fun _ _ => c_nonneg hk.le _)

theorem splice_bonds (hk : 0 < κ) (b : StateOn E) (f h q : Mask E) :
    bonds κ b ≤ price κ ^ ((sites f).card+(sites h).card) *
      bonds κ (splice b f h q) := by
  let D := sites f ∪ sites h
  let a i := if i ∈ D then price κ else 1
  have he : ∏ i, a i = price κ ^ D.card := by
    simp [a]
  have hc : D.card ≤ (sites f).card + (sites h).card := card_union_le _ _
  calc
    _ ≤ ∏ i, (a i * c κ (splice b f h q i)) := by
      apply prod_le_prod₀ (fun _ _ => c_nonneg hk.le _)
      intro i _
      by_cases hi : i ∈ D
      · simpa only [a,ite_eq_left hi] using state_cost hk (b i) (splice b f h q i)
      · have hh : f i ≠ true ∧ h i ≠ true := by simpa [D,mem_sites] using hi
        simp [a,hi,splice,hh.1,hh.2]
    _ ≤ _ := by
      rw [prod_mul_distrib,he]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (price_ge hk) hc) (bonds_nonneg hk _)

variable [Fintype V] {G : Graph V E} {b d : StateOn E} {u v : V} {h : Mask E}

theorem bonds_eq (hK : ∀ e, G.K e = κ) (b : StateOn E) :
    coeff G (asConfig b) = bonds κ b := by
  rw [coeff,Fintype.prod_sum_type]
  simp [J,asConfig,c,hK,bonds]

def weight (G : Graph V E) (κ : ℝ) (τ : Finset V → ℝ) (u : V) (b : StateOn E) :=
  internal (body G b u).card (bonds κ b) * τ (body G b u)^2

theorem weight_nonneg (hk : 0 < κ) (τ : Finset V → ℝ) (b : StateOn E) :
    0 ≤ weight G κ τ u b := by
  have hb := bonds_nonneg hk b
  unfold weight internal
  positivity

theorem weight_bound {τ σ : Finset V → ℝ} {D L : ℝ} {f q : Mask E}
    (hk : 0 < κ) (hc : Hull G (sites h) (body G b u) (body G (splice b f h q) u))
    (ht : τ (body G b u)^2 ≤ (D * L^(sites h).card)^2 * σ (body G (splice b f h q) u)^2) :
    weight G κ τ u b ≤ price κ^(sites f).card * D^2 * (2 * price κ * L^2)^(sites h).card *
      weight G κ σ u (splice b f h q) := by
  let C := body G (splice b f h q) u
  let A := body G b u
  let j := (sites h).card
  have hs : (2:ℝ)/2^A.card ≤ (2:ℝ)^j * (2/2^C.card) := by
    rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
    have hh := pow_le_pow_right₀ (show (1:ℝ) ≤ 2 by norm_num) hc.card
    rw [pow_add] at hh
    dsimp only [A,C,j]
    linarith
  unfold weight internal
  rw [mul_div_assoc,mul_div_assoc]
  have hh := mul_le_mul (splice_bonds hk b f h q) hs (by positivity)
    ((bonds_nonneg hk b).trans (splice_bonds hk b f h q))
  apply (mul_le_mul hh ht (sq_nonneg _) ((mul_nonneg (bonds_nonneg hk b)
    (by positivity)).trans hh)).trans
  dsimp only [C,A,j]
  rw [pow_add,mul_pow,mul_pow,mul_pow,pow_right_comm L]
  exact le_of_eq (by ring)

end Opening
#print axioms Opening.low_pos
#print axioms Opening.range_cost
#print axioms Opening.price_ge
#print axioms Opening.state_cost
#print axioms Opening.bonds_nonneg
#print axioms Opening.splice_bonds
#print axioms Opening.bonds_eq
#print axioms Opening.weight_nonneg
#print axioms Opening.weight_bound
