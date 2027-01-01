import LocalCubic

/-! Restoring an incident edge can increase a pair expectation by at
most tanh of its coupling times the neighboring pair expectation in
the graph with that same edge absent. -/
noncomputable section
namespace FieldParity.Local
open IsingCover IsingCover.Graph Finset Real
open scoped Classical
namespace Suscept

variable {V E : Type*} [DecidableEq V] (G : Graph V E)

def joins (e : E) (u v : V) :=
  (G.src e = u ∧ G.dst e = v) ∨ (G.src e = v ∧ G.dst e = u)

def fan (S : Finset E) (u : V) :=
  S.filter fun i => G.K i ≠ 0 ∧ (G.src i = u ∨ G.dst i = u)

theorem pair_eval (u v : V) (s : Spin V) :
    monomial (pair u v) s = spin (s u) * spin (s v) := by
  by_cases he : u = v
  · simp [pair,he,monomial]
    cases s v <;> norm_num [spin]
  · simp [pair,he,monomial]

theorem tanh_nn {k : ℝ} (h : 0 ≤ k) : 0 ≤ tanh k := by
  rw [tanh_eq_sinh_div_cosh]
  exact div_nonneg (sinh_nonneg_iff.mpr h) (cosh_pos _).le

variable [Fintype V] [Fintype E] {u v : V} {e : E}

theorem pair_joint (hj : joins G e u v) (y : V) :
    spinJoint G (pair u y) (foot G e) = spinSum G (pair v y) := by
  apply sum_congr rfl
  intro s _
  rw [pair_eval,pair_eval,foot_eval]
  have h : spin (s u) * spin (s u) = 1 := by cases s u <;> norm_num [spin]
  have ho : spin (s (G.src e)) * spin (s (G.dst e)) = spin (s u) * spin (s v) := by
    rcases hj with ⟨h₁,h₂⟩|⟨h₁,h₂⟩ <;> rw [h₁,h₂]
    ring
  rw [ho]
  linear_combination G.weight s * spin (s y) * spin (s v) * h

variable [DecidableEq E] {S : Finset E}

theorem restore (hK : ∀ i, 0 ≤ G.K i) (hh : ∀ i, 0 ≤ G.h i) (he : e ∉ S)
    (hj : joins G e u v) (y : V) :
    avg (onSet G (insert e S)) (pair u y) ≤ avg (onSet G S) (pair u y) +
      tanh (G.K e) * avg (onSet G S) (pair v y) := by
  have hn := gks₁ (onSet G S) (onK G hK S) hh
  have hz := (onSet G S).Z_pos
  have hg : cosh (G.K e) ≤ gain G S e :=
    le_add_of_nonneg_right (mul_nonneg (sinh_nonneg_iff.mpr (hK e)) (hn _))
  have hc := cosh_pos (G.K e)
  have hf : 0 ≤ avg (onSet G S) (pair u y) + tanh (G.K e) * avg (onSet G S) (pair v y) :=
    add_nonneg (hn _) (mul_nonneg (tanh_nn (hK e)) (hn _))
  rw [avg,sum_insert G he,Z_insert G he,
    show spinJoint (onSet G S) (pair u y) (foot G e) = _ from pair_joint (onSet G S) hj y]
  apply (div_le_iff₀ (mul_pos hz (hc.trans_le hg))).mpr
  apply le_trans _ (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hg hz.le) hf)
  rw [avg,avg,tanh_eq_sinh_div_cosh]
  exact le_of_eq (by field_simp)

end Suscept
end FieldParity.Local
#print axioms FieldParity.Local.Suscept.pair_eval
#print axioms FieldParity.Local.Suscept.tanh_nn
#print axioms FieldParity.Local.Suscept.pair_joint
#print axioms FieldParity.Local.Suscept.restore
