import Cover
import IsingBounds.Circle
import IsingBounds.Spectrum

/-! The partition sum of an arbitrary finite indexed-bond ferromagnet,
including repeated bonds and loops, in finite Lee–Yang form. -/
noncomputable section
open Finset Real IsingBounds
namespace IsingCover.Graph

variable {V E : Type*} {N : ℕ}

def withField (G : Graph V E) (h : ℝ) : Graph V E :=
  {G with h := fun _ => h}

def config (p : V ≃ Fin N) : Finset (Fin N) ≃ Spin V where
  toFun S v := decide (p v ∉ S)
  invFun s := univ.filter fun i => s (p.symm i) = false
  left_inv S := by ext i; simp
  right_inv s := by
    funext v
    simp

def factor (G : Graph V E) (p : V ≃ Fin N) (S : Finset (Fin N)) (e : E) :=
  if p (G.src e) ∈ S ↔ p (G.dst e) ∈ S then (1:ℝ) else exp (-2*G.K e)

def activity (G : Graph V E) (p : V ≃ Fin N) (s : Finset E) (S : Finset (Fin N)) :=
  ∏ e ∈ s, G.factor p S e

variable (G : Graph V E) (p : V ≃ Fin N)

theorem ferro (hK : ∀ e, 0 ≤ G.K e) (s : Finset E) : Ferro (G.activity p s) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [show G.activity p ∅ = fun _ => 1 by ext; simp [activity]]
    exact Ferro.base
  | @insert e s he ih =>
    by_cases h : p (G.src e) = p (G.dst e)
    · rw [show G.activity p (insert e s) = G.activity p s by
        ext; simp [activity,prod_insert he,factor,h]]
      exact ih
    rw [show G.activity p (insert e s) =
        edgeCoeff (G.activity p s) (p (G.src e)) (p (G.dst e)) (exp (-2*G.K e)) by
      funext S; rw [activity,prod_insert he,mul_comm]; rfl]
    exact Ferro.edge ih _ _ h _ (exp_pos _).le (exp_le_one_iff.2
      (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (hK _)))

theorem interaction_config (S : Finset (Fin N)) (e : E) :
    interaction (G.K e) (config p S (G.src e)) (config p S (G.dst e)) =
    exp (G.K e) * G.factor p S e := by
  by_cases a : p (G.src e) ∈ S <;> by_cases b : p (G.dst e) ∈ S <;>
    simp [config,interaction,spin,factor,a,b] <;> rw [←exp_add] <;> congr 1 <;> ring

variable [Fintype V] [Fintype E]

omit [Fintype E] in
theorem field_config (h : ℝ) (S : Finset (Fin N)) :
    (∏ v, field h (config p S v)) = exp (N*h) * exp (-2*h)^S.card := by
  have H : (∏ v, field h (config p S v)) =
      ∏ i, exp h * (if i ∈ S then exp (-2*h) else 1) := by
    apply Fintype.prod_equiv p
    intro v
    by_cases hv : p v ∈ S <;> simp [config,field,spin,hv]
    rw [←exp_add]
    congr 1
    ring
  rw [H,prod_mul_distrib,←prod_filter,filter_mem_eq_inter,univ_inter,prod_const,
    prod_const,card_univ,Fintype.card_fin,exp_nat_mul]

theorem weight_config (h : ℝ) (S : Finset (Fin N)) :
    (G.withField h).weight (config p S) =
    exp ((∑ e, G.K e) + N*h) * (G.activity p univ S * exp (-2*h)^S.card) := by
  change (∏ v, field h (config p S v)) *
    (∏ e, interaction (G.K e) (config p S (G.src e)) (config p S (G.dst e))) = _
  simp_rw [field_config,interaction_config]
  rw [prod_mul_distrib,←exp_sum,exp_add,activity]
  ring

variable [DecidableEq V]

theorem Z_config (h : ℝ) :
    (G.withField h).Z =
    exp ((∑ e, G.K e) + N*h) * partition (G.activity p univ) (exp (-2*h)) := by
  rw [Z,←Equiv.sum_comp (config p),partition,mul_sum]
  exact sum_congr rfl fun S _ => G.weight_config p h S

end IsingCover.Graph
#print axioms IsingCover.Graph.ferro
#print axioms IsingCover.Graph.Z_config
