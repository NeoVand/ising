import ZeroDecay
import Tower
noncomputable section
namespace FieldParity.Local.Zero
open Finset IsingCover Real Filter Topology IsingWind.Flat
open scoped Classical
variable {V E : Type} [DecidableEq V]

variable [Fintype V] [Fintype E] (G : Graph V E)
variable {B : Net V} {R : ℕ}

theorem outside_estimate (hk : ∀ e, 0 ≤ G.K e) (hh : ∀ v, 0 ≤ G.h v)
    (hg : Growth G B) (ht : contraction G B R) (n : ℕ) :
    small G (B (n*R)) (budget R * exp (-(n:ℝ))) := by
  intro x
  induction n generalizing x with
  | zero =>
    rw [Nat.cast_zero,neg_zero,exp_zero,mul_one]
    exact le_trans (sum_le_sum_of_subset_of_nonneg (subset_univ _)
      (fun z _ _ => gks₁ G hk hh (pair x z))) (global_row G hk hh hg ht x)
  | succ n ih =>
    rw [Nat.succ_mul,add_comm (n*R),Nat.cast_succ,neg_add_rev,exp_add,mul_left_comm]
    apply row_le G ht x _ (mul_nonneg (budget_pos _) (exp_pos _).le)
    · intro y hy
      have hs : univ \ B (R+n*R) x ⊆ univ \ B (n*R) y := by
        intro z hz
        exact mem_sdiff.mpr ⟨mem_univ _,fun h => (mem_sdiff.mp hz).2 (hg.add hy h)⟩
      exact (sum_le_sum_of_subset_of_nonneg hs
        (fun a _ _ => gks₁ G hk hh (pair y a))).trans (ih y)
    intro z hz hz'
    exact (mem_sdiff.mp hz).2 (hg.nested x _ _ (Nat.le_add_right _ _) hz')

theorem decay_choice (R : ℕ) : ∃ n : ℕ,
    (bound (n*R+1):ℝ)^4 * (budget R * exp (-(n:ℝ))) ≤ exp (-1) := by
  have hs := IsingTower.absorb (a:=1/2) (b:=1) (C:=(2*(R:ℝ)+3)^12 * budget R)
    (by norm_num) 12
  obtain ⟨n,hn,h₂⟩ := (hs.and (eventually_ge_atTop (2:ℕ))).exists
  refine ⟨n,?_⟩
  have hu : (2:ℝ) ≤ n := by exact_mod_cast h₂
  have he : (bound (n*R+1):ℝ)^4 ≤ (2*(R:ℝ)+3)^12 * (n:ℝ)^12 := by
    unfold bound
    push_cast
    rw [←pow_mul,←mul_pow]
    apply pow_le_pow_left₀ (by positivity) _ (3*4)
    nlinarith
  unfold IsingTower.scale at hn
  rw [neg_one_mul] at hn
  apply le_trans (mul_le_mul_of_nonneg_right he (mul_nonneg (budget_pos _) (exp_pos _).le))
  apply le_trans _ (hn.trans (exp_le_exp.mpr (by linarith)))
  exact le_of_eq (by ring)

theorem uniform (R : ℕ) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
      (G : Graph V E) (B : Net V), (∀ e, 0 ≤ G.K e) → (∀ v, G.h v = 0) →
      Growth G B → contraction G B R →
      ∀ (U W : Finset V) (x : V) (s : ℕ),
      (∑ a ∈ univ.filter (large G U W x s), mass G a) / G.Z^2 ≤ exp (1 - c₀*s) := by
  obtain ⟨n,hn⟩ := decay_choice R
  have hd : 0 < bound (n*R+1) := by unfold bound; positivity
  refine ⟨1 / (2*(bound (n*R+1):ℝ)),by positivity,?_⟩
  intro V E _ _ _ G B hk hh hg ht U W x s
  rw [div_mul_eq_mul_div,one_mul]
  exact volume G hk hh (hg.chart (n*R)) hd (mul_nonneg (budget_pos _) (exp_pos _).le)
    (outside_estimate G hk (fun v => (hh v).ge) hg ht n) hn U W x s

end FieldParity.Local.Zero
#print axioms FieldParity.Local.Zero.outside_estimate
#print axioms FieldParity.Local.Zero.decay_choice
#print axioms FieldParity.Local.Zero.uniform
