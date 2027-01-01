import CloseMinor

/-! Restrict the minor sum to replica pairs which disagree in both
spins. The two squared norms then add to the sum of the squared
ordinary and marked traces. This retains the sharp constant. -/
noncomputable section
namespace FieldParity.Local.Zero
open Finset

theorem signed_minor_cauchy {I : Type} [Fintype I] (u v z : I → ℝ)
    (hc : ∀ i, (z i)^3 = z i) (hb : ∀ i, (z i)^2 ≤ 1) {N P H : ℝ}
    (hp : P^2 ≤ N^2)
    (hd : ∑ i, (u i - v i)^2 = 2 * (N^2 - H))
    (hu : ∑ i, z i * (u i)^2 = P*N/2)
    (hv : ∑ i, z i * (v i)^2 = -(P*N/2))
    (hx : ∑ i, (z i)^2 * (u i)^2 = (N^2 + P^2)/4)
    (hy : ∑ i, (z i)^2 * (v i)^2 = (N^2 + P^2)/4) :
    P^2 ≤ 2 * (N^2 - H) := by
  let f := fun i => z i * (u i - v i)
  let g := fun i => (z i)^2 * (u i + v i)
  have ha : ∑ i, f i * g i = P*N := by
    calc
      _ = ∑ i, (z i * (u i)^2 - z i * (v i)^2) := by
        apply sum_congr rfl
        intro i _
        calc
          _ = (z i)^3 * ((u i)^2 - (v i)^2) := by unfold f g; ring
          _ = _ := by rw [hc,mul_sub]
      _ = _ := by rw [sum_sub_distrib,hu,hv]; ring
  have hs : (∑ i, (f i)^2) + (∑ i, (g i)^2) = N^2 + P^2 := by
    rw [←sum_add_distrib]
    calc
      _ = ∑ i, 2 * ((z i)^2 * (u i)^2 + (z i)^2 * (v i)^2) := by
        apply sum_congr rfl
        intro i _
        have he : ((z i)^2)^2 = (z i)^2 := by
          calc
            _ = (z i)^3 * z i := by ring
            _ = _ := by rw [hc,sq]
        simp only [f,g,mul_pow,he]
        ring
      _ = _ := by rw [←mul_sum,sum_add_distrib,hx,hy]; ring
  have hm : ∑ i, (f i)^2 ≤ 2 * (N^2 - H) := by
    rw [←hd]
    apply sum_le_sum
    intro i _
    rw [show (f i)^2 = (z i)^2 * (u i - v i)^2 by exact mul_pow _ _ _]
    exact mul_le_of_le_one_left (sq_nonneg _) (hb i)
  apply le_trans _ hm
  have hh := sum_mul_sq_le_sq_mul_sq univ f g
  rw [ha,eq_sub_of_add_eq' hs] at hh
  by_contra! h
  have ht := mul_pos (sub_pos.mpr h) (sub_pos.mpr (h.trans_le hp))
  nlinarith only [ht,hh]

theorem sign_diff {a b : ℝ} (ha : a^2 = 1) (hb : b^2 = 1) :
    ((a-b)/2)^3 = (a-b)/2 ∧ ((a-b)/2)^2 ≤ 1 ∧ ((a-b)/2)^2 = (1-a*b)/2 := by
  rcases sq_eq_one_iff.mp ha with rfl|rfl <;>
    rcases sq_eq_one_iff.mp hb with rfl|rfl <;> norm_num

namespace Minor
variable {V : Type} [Fintype V]
abbrev Quad (V : Type) := (V × V) × V × V

def z (s : V → ℝ) (a : Quad V) :=
  ((s a.1.1 - s a.1.2)/2) * ((s a.2.1 - s a.2.2)/2)

omit [Fintype V] in
theorem spin_sign (s : V → ℝ) (hs : ∀ x, (s x)^2 = 1) (a : Quad V) :
    (z s a)^3 = z s a ∧ (z s a)^2 ≤ 1 := by
  have h := sign_diff (hs a.1.1) (hs a.1.2)
  have k := sign_diff (hs a.2.1) (hs a.2.2)
  unfold z
  rw [mul_pow,h.1,k.1,mul_pow]
  exact ⟨rfl,(mul_le_of_le_one_left (sq_nonneg _) h.2.1).trans k.2.1⟩

def swap (a : Quad V) : Quad V := (a.1,a.2.swap)

theorem flip_sum (f : Quad V → ℝ) :
    ∑ a, f a = ∑ a, f (swap a) :=
  Fintype.sum_equiv (Equiv.prodCongr (Equiv.refl _) (Equiv.prodComm _ _))
    _ _ (fun _ => rfl)

omit [Fintype V] in
theorem flip_sign (s : V → ℝ) (a : Quad V) : z s (swap a) = -z s a := by
  simp only [z,swap,Prod.fst_swap,Prod.snd_swap]
  ring

end Minor
end FieldParity.Local.Zero
#print axioms FieldParity.Local.Zero.signed_minor_cauchy
#print axioms FieldParity.Local.Zero.Minor.spin_sign
#print axioms FieldParity.Local.Zero.Minor.flip_sum
