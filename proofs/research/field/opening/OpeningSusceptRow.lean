import OpeningSusceptEdge

/-! A spin flip at an isolated site and a weighted sum over the other
source. The weight w at an endpoint may vary by a factor a per step. -/
noncomputable section
namespace FieldParity.Local.Suscept
open IsingCover IsingCover.Graph Finset Real
open scoped Classical
variable {V E : Type*} [DecidableEq V] (G : Graph V E)

def toggle (u : V) : Equiv.Perm (Spin V) where
  toFun s v := if v = u then !(s v) else s v
  invFun s v := if v = u then !(s v) else s v
  left_inv s := by funext v; by_cases h : v = u <;> simp [h]
  right_inv s := by funext v; by_cases h : v = u <;> simp [h]

variable [Fintype V] [Fintype E] [DecidableEq E] {S : Finset E} {u v : V} {e : E}

theorem spin_flip (hh : ∀ i, G.h i = 0) (hi : fan G S u = ∅) (s : Spin V) :
    (onSet G S).weight (toggle u s) = (onSet G S).weight s := by
  unfold weight
  congr 1
  · exact prod_congr rfl (fun i _ => by simp [onSet,field,hh i])
  apply prod_congr rfl
  intro e _
  by_cases he : e ∈ S
  · by_cases hk : G.K e = 0
    · simp [onSet,hk,interaction]
    have hx : ¬ (G.src e = u ∨ G.dst e = u) := by
      intro h
      have hm : e ∈ fan G S u := mem_filter.mpr ⟨he,hk,h⟩
      simp [hi] at hm
    simp [onSet,toggle,(not_or.mp hx).1,(not_or.mp hx).2]
  · simp [onSet,he,interaction]

theorem vanish (hh : ∀ i, G.h i = 0) (hi : fan G S u = ∅) (hv : v ≠ u) :
    avg (onSet G S) (pair u v) = 0 := by
  let f := fun s => (onSet G S).weight s * monomial (pair u v) s
  have ha (s : Spin V) : f (toggle u s) = - f s := by
    unfold f
    rw [spin_flip _ hh hi,pair_eval,pair_eval]
    have hs : spin (toggle u s u) = -spin (s u) := by cases he : s u <;> simp [toggle,he,spin]
    rw [hs,show toggle u s v = s v by simp [toggle,hv]]
    ring
  have he := Equiv.sum_comp (toggle u) f
  simp only [ha,sum_neg_distrib] at he
  have hz : spinSum (onSet G S) (pair u v) = 0 := by
    change ∑ s, f s = 0
    linarith
  rw [avg,hz,zero_div]

def row (S : Finset E) (w : V → ℝ) (u : V) :=
  ∑ y, w y * avg (onSet G S) (pair u y)

theorem isolated (hh : ∀ i, G.h i = 0) (hi : fan G S u = ∅) (w : V → ℝ) :
    row G S w u = w u := by
  unfold row
  rw [sum_eq_single_of_mem u (mem_univ _)]
  · have h : spinSum (onSet G S) (pair u u) = (onSet G S).Z :=
      by simp [pair,spinSum,monomial,Z]
    rw [avg,h,div_self (onSet G S).Z_pos.ne',mul_one]
  intro y _ hy
  rw [vanish _ hh hi hy,mul_zero]

theorem row_step (hK : ∀ i, 0 ≤ G.K i) (hh : ∀ i, 0 ≤ G.h i)
    (he : e ∉ S) (hj : joins G e u v) {w : V → ℝ} (hw : ∀ y, 0 ≤ w y) :
    row G (insert e S) w u ≤ row G S w u + tanh (G.K e) * row G S w v := by
  unfold row
  rw [mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro y _
  have h := mul_le_mul_of_nonneg_left (restore G hK hh he hj y) (hw y)
  rwa [mul_add,mul_left_comm (w y) (tanh _)] at h

end FieldParity.Local.Suscept
#print axioms FieldParity.Local.Suscept.spin_flip
#print axioms FieldParity.Local.Suscept.vanish
#print axioms FieldParity.Local.Suscept.isolated
#print axioms FieldParity.Local.Suscept.row_step
