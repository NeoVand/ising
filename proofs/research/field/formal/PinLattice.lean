import PinEnergy
open Finset IsingCover IsingCover.Periodic
noncomputable section
namespace HardPin

variable {V D : Type*} [Fintype D] [AddCommGroup V] [Fintype V] [DecidableEq V]
omit [AddCommGroup V] in
theorem field_diff (s : Spin V) (i : V) (h : ℝ) :
    (∑ v, h * spin (Function.update s i false v)) -
    (∑ v, h * spin (Function.update s i true v)) = -2*h := by
  rw [← sum_sub_distrib]
  convert Finset.sum_ite_eq' (univ : Finset V) i (fun _ => -2*h) using 1
  · apply sum_congr rfl
    intro v _
    by_cases e : v=i
    · simp [e,spin]; ring
    · simp [e]
  · simp

theorem edge_diff (r : D → V) (hr : ∀ j, r j ≠ 0) (hd : Fintype.card D = 3)
    (s : Spin V) (i : V) (k : ℝ) :
    (∑ a : V × D, k * spin (Function.update s i false a.1) *
      spin (Function.update s i false (a.1 + r a.2))) -
    (∑ a : V × D, k * spin (Function.update s i true a.1) *
      spin (Function.update s i true (a.1 + r a.2))) =
      -2*k * (6-2*degree (adj r i) s) := by
  rw [Fintype.sum_prod_type_right, Fintype.sum_prod_type_right, ← sum_sub_distrib]
  have hc : (6:ℝ) = Fintype.card (D ⊕ D) := by simp [hd]
  rw [hc,← spin_degree,Fintype.sum_sum_type,← sum_add_distrib,mul_sum]
  exact sum_congr rfl (fun j _ => interaction_diff i (r j) (hr j) k s)

variable {B : Type*} [AddCommGroup B] (Γ : AddSubgroup B) (d : D → B)
  [Fintype (B ⧸ Γ)] [DecidableEq (B ⧸ Γ)]
  {p k h : ℝ}

theorem periodic_odds (hr : ∀ j, proj Γ (d j) ≠ 0)
    (hd : Fintype.card D = 3) (i : B ⧸ Γ) (k h : ℝ) :
    Odds (lattice Γ d (fun _ => k) h) i
      (fun s => heat (Spin.bond k) (Spin.activity k h)
        (degree (adj (proj Γ ∘ d) i) s)) := by
  intro s
  let G := lattice Γ d (fun _ => k) h
  let m := degree (adj (proj Γ ∘ d) i) s
  let a := Spin.activity k h * (1+Spin.bond k)^m
  let x := Function.update s i false
  let y := Function.update s i true
  have rat : G.weight x / G.weight y = a := by
    rw [Graph.weight_exp,Graph.weight_exp,← Real.exp_sub]
    unfold a Spin.activity Spin.bond
    rw [add_sub_cancel,← Real.exp_nat_mul,← Real.exp_add]
    congr 1
    have he := edge_diff (proj Γ ∘ d) hr hd s i k
    simp only [G,lattice,x,y,m,Function.comp_apply] at he ⊢
    linarith only [field_diff s i h, he]
  change a/(1+a) = G.weight x/(G.weight x+G.weight y)
  rw [← rat]
  have hx := G.weight_pos x
  have hy := G.weight_pos y
  field_simp
  ring

variable {T : Type*} [MetricSpace T] (z : B ⧸ Γ → T) {δ : ℝ}
def periodic (hr : ∀ j, proj Γ (d j) ≠ 0)
    (hd : Fintype.card D = 3) (hp : Spin.Regime p (Spin.bond k) (Spin.activity k h))
    (tiny : ∀ (i : B ⧸ Γ) j, dist (z i) (z (i+proj Γ (d j))) ≤ δ) :
    Contract (lattice Γ d (fun _ => k) h) z δ (D ⊕ D) where
  neigh := adj (proj Γ ∘ d)
  size := by simp [hd]
  prob i s := heat (Spin.bond k) (Spin.activity k h) (degree (adj (proj Γ ∘ d) i) s)
  step i j := by
    cases j with
    | inl j => exact tiny i j
    | inr j =>
      have ht := tiny (i-proj Γ (d j)) j
      rw [sub_add_cancel,dist_comm] at ht
      exact ht
  odds i := periodic_odds Γ d hr hd i k h
  cap i t := degree_cap hp (by simp [hd]) _ t

end HardPin
#print axioms HardPin.periodic_odds
#print axioms HardPin.periodic
