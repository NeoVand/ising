import LocalOdd
noncomputable section
namespace FieldParity.Local
open IsingCover IsingCover.Graph Finset Real
open scoped Classical
variable {V E : Type*} (G : Graph V E) (a : Config V E)
variable [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

omit [DecidableEq E] in
theorem pointwise {f : Mask E} {n : ℕ} (hl : FieldColor.Local G f n)
    (hK : ∀ i, 0 ≤ G.K i) (hh : ∀ v, 0 ≤ G.h v) (r : V) :
    (n:ℝ) * ((if selected G f r a then mass G a else 0) * ((odd G a f).card - (1:ℝ))) ≤
      ∑ x : V, if other G f r x a then mass G a else 0 := by
  by_cases ha : selected G f r a
  · have ht := count_sites G a hl ha.1 _ (erase_subset r (odd G a f))
    have he : ((odd G a f).erase r).card = (odd G a f).card - 1 := card_erase_of_mem ha.2
    rw [he,Nat.cast_sub (card_pos.mpr ⟨r,ha.2⟩),Nat.cast_one] at ht
    have hh' := mul_le_mul_of_nonneg_right ht (mass_nonneg G hK hh a)
    rw [sum_mul,mul_assoc,mul_comm (_ - _)] at hh'
    simpa [other,ha,ite_mul] using hh'
  · simp [other,ha]

theorem charge_root (hK : ∀ i, 0 ≤ G.K i) {h : ℝ} (hp : 0 ≤ h) (hh : ∀ v, h ≤ G.h v)
    {f : Mask E} {n : ℕ} (hl : FieldColor.Local G f n) (r : V) :
    ((1 + cosh (2*h)^n) * n) * ∑ b, (if selected G f r b then mass G b else 0) *
      ((odd G b f).card - (1:ℝ)) ≤
      2 * (Fintype.card V:ℝ) * ∑ b, if selected G f r b then mass G b else 0 := by
  have hu := sum_le_sum (s:=univ) (fun x _ => charge_other G hK hp hh hl r x)
  simp only [sum_const,card_univ,nsmul_eq_mul,← mul_sum,sum_filter] at hu
  rw [mul_left_comm (Fintype.card V:ℝ),← mul_assoc] at hu
  refine le_trans ?_ hu
  rw [mul_assoc]
  have ht := cosh_pos (2*h)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [mul_sum,sum_comm (s:=univ) (t:=univ) (f:=fun x b => if other G f r x b then mass G b else 0)]
  exact sum_le_sum fun b _ => pointwise G b hl hK (fun i => hp.trans (hh i)) r

omit [DecidableEq E] in
theorem select_sum (f : Mask E) :
    (∑ r, if selected G f r a then mass G a else 0) =
      (if FieldParity.Empty G a then mass G a else 0) * (odd G a f).card := by
  by_cases ha : FieldParity.Empty G a
  · simp [selected,ha,mul_comm]
  · simp [selected,ha]

theorem raw_pair (hK : ∀ i, 0 ≤ G.K i) {h : ℝ} (hp : 0 ≤ h) (hh : ∀ v, h ≤ G.h v)
    {f : Mask E} {n : ℕ} (hl : FieldColor.Local G f n) :
    ((1 + cosh (2*h)^n) * n) * ∑ b, (if FieldParity.Empty G b then mass G b else 0) *
      ((odd G b f).card * ((odd G b f).card - (1:ℝ))) ≤
      2 * (Fintype.card V:ℝ) * ∑ b, (if FieldParity.Empty G b then mass G b else 0) *
        (odd G b f).card := by
  have ht := sum_le_sum (s:=univ) fun r _ => charge_root G hK hp hh hl r
  simp only [← mul_sum] at ht
  rw [sum_comm, sum_comm (s:=univ) (t:=univ)
    (f:=fun r b => if selected G f r b then mass G b else 0)] at ht
  simpa only [← sum_mul, select_sum,mul_assoc] using ht

theorem pair_bound (hK : ∀ i, 0 ≤ G.K i) {h : ℝ} (hp : 0 ≤ h) (hh : ∀ v, h ≤ G.h v)
    {f : Mask E} {n : ℕ} (hl : FieldColor.Local G f n) (hn : 0 < n) :
    (∑ b, (if FieldParity.Empty G b then mass G b / G.Z^2 else 0) *
      ((odd G b f).card * ((odd G b f).card - (1:ℝ)))) ≤
      2 * Fintype.card V / ((1 + cosh (2*h)^n) * n) *
      ∑ b, (if FieldParity.Empty G b then mass G b / G.Z^2 else 0) * (odd G b f).card := by
  have hc := cosh_pos (2*h)
  have hz := G.Z_pos
  have ht := raw_pair G hK hp hh hl
  rw [mul_comm] at ht
  have hu := (le_div_iff₀ (by positivity : 0 < ((1 + cosh (2*h)^n) * n))).mpr ht
  rw [mul_div_right_comm] at hu
  have he (b : Config V E) :
      (if FieldParity.Empty G b then mass G b / G.Z^2 else 0) =
      (if FieldParity.Empty G b then mass G b else 0) / G.Z^2 := by split <;> simp
  have hm (u v : ℝ) : u / G.Z^2 * v = (u * v) * (G.Z^2)⁻¹ := by
    rw [div_eq_mul_inv,mul_right_comm]
  simp only [he,hm,← sum_mul]
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right hu (by positivity)

end FieldParity.Local
#print axioms FieldParity.Local.pointwise
#print axioms FieldParity.Local.charge_root
#print axioms FieldParity.Local.raw_pair
#print axioms FieldParity.Local.pair_bound
