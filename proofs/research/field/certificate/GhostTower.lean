import GhostProduct
noncomputable section
open Real Filter Topology
namespace GhostTail

theorem geometric {p : ℕ → ℝ} {B P : ℝ} (hP : Tendsto p atTop (𝓝 P))
    (h : ∀ j, 0 ≤ p j - p (j+1) ∧ p j - p (j+1) ≤ B*(1/2:ℝ)^(j+1)) :
    0 ≤ p 0 - P ∧ p 0 - P ≤ B := by
  have claim (j : ℕ) : p j ≤ p 0 ∧ p 0 ≤ p j + B - B*(1/2:ℝ)^j := by
    induction j with
    | zero => simp
    | succ j ih =>
      obtain ⟨h1,h2⟩ := h j
      rw [pow_succ] at h2 ⊢
      constructor <;> linarith
  have hz := tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  have u := le_of_tendsto hP (Eventually.of_forall fun j => (claim j).1)
  have l : p 0 ≤ P+B-B*0 :=
    le_of_tendsto_of_tendsto tendsto_const_nhds
      ((hP.add_const B).sub (hz.const_mul B)) (Eventually.of_forall fun j => (claim j).2)
  constructor <;> linarith

theorem bulk {p : ℕ → ℝ} {q P n : ℝ} (hP : Tendsto p atTop (𝓝 P))
    (hn : 0 < n) (_hq : 0 ≤ q) (hq' : q < 1)
    (h : ∀ j, ∃ u v : ℝ, ∃ a b c : ℕ, 0 < (a:ℝ) ∧ 0 < (b:ℝ) ∧ 0 < (c:ℝ) ∧
        let f (x y : ℝ) (r : ℕ) := exp (-(2*r*(n*2^j)*(x-y)))
        ((1-q)^a ≤ f (p j) u a ∧ f (p j) u a ≤ 1) ∧
        ((1-q)^b ≤ f u v b ∧ f u v b ≤ 1) ∧
        ((1-q)^c ≤ f v (p (j+1)) c ∧ f v (p (j+1)) c ≤ 1)) :
    0 ≤ p 0 - P ∧ p 0 - P ≤ -3*log (1-q)/n := by
  apply geometric hP
  intro j
  obtain ⟨u,v,a,b,c,ha,hb,hc,h1,h2,h3⟩ := h j
  have hn' : 0 < n*2^j := by positivity
  have A := step hq' hn' ha h1
  have B := step hq' hn' hb h2
  have C := step hq' hn' hc h3
  have aux : -3 * log (1-q) / n * (1/2:ℝ)^(j+1) = 3*(-log (1-q)/(2*(n*2^j))) := by
    rw [div_pow, one_pow, pow_succ]
    field_simp
  rw [aux]
  constructor <;> linarith
end GhostTail
#print axioms GhostTail.geometric
#print axioms GhostTail.bulk
