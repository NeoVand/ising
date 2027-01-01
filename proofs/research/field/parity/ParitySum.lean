import ParityFourier
noncomputable section
namespace FieldParity
open IsingCover IsingCover.Graph
open scoped Classical
variable {V E : Type*} (G : Graph V E)
  [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

def transform (f : Mask E) (u v : Spin V → ℝ) :=
  ∑ x : Spin V, ∑ t : Spin V, G.coverWeight f (rotate (x,t)) * u x * v t

def mass (a : Config V E) :=
  coeff G a * (Fintype.card (Spin V):ℝ) * ∑ t, gate G a t

omit [DecidableEq E] in
theorem mass_nonneg (hK : ∀ i, 0 ≤ G.K i) (hh : ∀ i, 0 ≤ G.h i) (a : Config V E) :
    0 ≤ mass G a := by
  unfold mass
  refine mul_nonneg (mul_nonneg (Finset.prod_nonneg ?_) (Nat.cast_nonneg _))
    (Finset.sum_nonneg ?_)
  · intro i _
    apply c_nonneg
    cases i with
    | inl v => exact hh v
    | inr e => exact hK e
  · intro t _
    by_cases hv : Valid G a t
    · rw [valid_gate G a hv]; norm_num
    · rw [gate_zero G a hv]

def Parity (a : Config V E) (u : Spin V → ℝ) :=
  ∀ x, boundary G a x * u x = 1

def Pass (a : Config V E) (f : Mask E) (v : Spin V → ℝ) :=
  ∀ t, Valid G a t → flux G a f t * v t = 1

omit [DecidableEq E] in
theorem project (a : Config V E) (f : Mask E) {u v : Spin V → ℝ} (hu : Char u) (hv : Char v) :
    (∑ x : Spin V, ∑ t : Spin V,
      coeff G a * gate G a t * boundary G a x * flux G a f t * u x * v t) =
    if Parity G a u ∧ Pass G a f v then mass G a else 0 := by
  have hx : (∑ x, boundary G a x * u x) =
      if Parity G a u then (Fintype.card (Spin V):ℝ) else 0 := by
    split_ifs with h
    · simp [show ∀ x, boundary G a x * u x = 1 from h]
    · unfold Parity at h
      push Not at h
      obtain ⟨x,h⟩ := h
      simpa using kill (fun _ => 1) _ ((boundary_char G a).mul hu) h (fun _ => rfl)
  have ht : (∑ t, gate G a t * (flux G a f t * v t)) =
      if Pass G a f v then ∑ t, gate G a t else 0 := by
    split_ifs with h
    · apply Finset.sum_congr rfl
      intro t _
      by_cases hv' : Valid G a t
      · rw [h t hv', mul_one]
      · rw [gate_zero G a hv', zero_mul]
    · unfold Pass at h
      push Not at h
      obtain ⟨t,ht,h⟩ := h
      exact kill _ _ ((flux_char G a f).mul hv) h (gate_move G a ht)
  calc
    _ = coeff G a * (∑ x, boundary G a x * u x) *
        (∑ t, gate G a t * (flux G a f t * v t)) := by
      rw [Finset.mul_sum _ _ (coeff G a),Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro x _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro t _
      ring
    _ = _ := by rw [hx, ht]; unfold mass; split_ifs <;> simp_all

theorem sieve (f : Mask E) {u v : Spin V → ℝ} (hu : Char u) (hv : Char v) :
    transform G f u v = ∑ a, if Parity G a u ∧ Pass G a f v then mass G a else 0 := by
  unfold transform
  simp only [expand, Finset.sum_mul]
  conv_lhs =>
    arg 2
    ext x
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun a _ => project G a f hu hv)
end FieldParity
#print axioms FieldParity.mass_nonneg
#print axioms FieldParity.project
#print axioms FieldParity.sieve
