import ConeNewman

/-! Physical finite-volume bound for the mass of too few Euclidean
cone points. Only the event of many two-component slabs remains. -/
noncomputable section
open Finset IsingCover FieldParity Real
open scoped Classical
namespace ConeMass
variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
  {M : Finset V} {u v : V} {J h c : ℝ}

theorem total_cov (G : Graph V E) (huv : u ≠ v) :
    Chart.total G {u,v} = G.covariance u v := by
  rw [physical G huv]
  simp [spinJoint,spinSum,monomial,Graph.covariance,Graph.mean,Graph.moment,mul_assoc]

theorem volume (G : Graph V E) (hk : ∀ e, 0 ≤ G.K e) (hp : 0 ≤ h)
    (hh : ∀ v, h ≤ G.h v) (hu : u ∈ M) (s : ℕ) :
    Chart.mass G M (fun x => s < x.1.card) ≤ 2 * exp (-log (cosh (2*h))*s) := by
  have ht := cosh_pos (2*h)
  refine le_trans ((event_subset hk (fun _ _ h => Nat.le_of_lt h)).trans
    (size_bound G hk hp hh hu s)) ?_
  rw [neg_mul,exp_neg,mul_comm (log _),exp_nat_mul,exp_log ht,←div_eq_mul_inv]
  exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)

open Chart

theorem field_cones (hp : 0 ≤ h) (hJ : 0 < J) (C : ℕ) (hc : 0 < c) :
    ∃ A : ℕ, 0 < A ∧ ∀ l : ℕ, 2 ≤ l →
    ∃ N : ℕ, 0 < N ∧ ∃ B : ℝ, 1 < B ∧
    ∀ {V E : Type} [Fintype E] [Fintype V] [DecidableEq V]
      (G : Graph V E) (H : Chart V (ℤ × ℤ)), Box H G →
      (∀ e, G.K e = J) → (∀ v, G.h v = h) →
      ∀ (k : ℕ) (a b : V), 2*N ≤ k → 8*l ≤ k → H.height a = 0 → H.height b = (k:ℤ) →
      Chart.mass G {a,b} (fun x => (points H B x.1).card ≤ k/N) ≤
        2 * exp (-log (cosh (2*h))*(C*k:ℕ)) +
        Chart.mass G {a,b} (fun x => x.1.card ≤ C*k ∧ extra H G c A l k x) +
        exp (-(log 2/(2*N))*k) * G.covariance a b := by
  obtain ⟨A,ha,hf⟩ := reduction h hJ C hc
  refine ⟨A,ha,?_⟩
  intro l hl
  obtain ⟨N,hN,B,hB,he⟩ := hf l hl
  refine ⟨N,hN,B,hB,?_⟩
  intro V E _ _ _ G H hb hk hh k a b ht hd hu hv
  have hn : a ≠ b := by
    rintro rfl
    omega
  have hK (e) : 0 ≤ G.K e := (hk e).symm ▸ hJ.le
  have hm := he G H hb hk hh k a b ht hd hu hv
  rw [total_cov G hn] at hm
  apply hm.trans
  exact add_le_add (add_le_add (volume G hK hp (fun i => (hh i).ge) (mem_insert_self a _) _) le_rfl)
    le_rfl

end ConeMass
#print axioms ConeMass.total_cov
#print axioms ConeMass.volume
#print axioms ConeMass.field_cones
