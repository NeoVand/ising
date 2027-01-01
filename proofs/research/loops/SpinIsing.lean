import SpinDecay
open Finset IsingBand Filter Asymptotics
noncomputable section
namespace Spin

/-! # Explicit physical statements and independence of the Perron gauge -/

section Perron
variable {α : Type} [Fintype α] {W : α → α → ℝ}

/-- Choosing another positive eigenvector in the definition of the
normalized transition leaves both its kernel and leading value unchanged. -/
theorem perron_unique (o : α) (hp : ∀ x y, 0 < W x y)
    {v w : α → ℝ} (hv : ∀ x, 0 < v x) (hw : ∀ x, 0 < w x)
    {a b : ℝ} (ha : 0 < a) (hva : ∀ x, evolve W v x = a*v x)
    (hwb : ∀ x, evolve W w x = b*w x) :
    a = b ∧ kernel W v = kernel W w := by
  let _ : Nonempty α := ⟨o⟩
  obtain ⟨H⟩ := comparable o hp
  have h1 := kernel_one H hv
  have hk := kernel_pos H hv
  let f := fun x => w x / v x
  have he (x : α) : evolve (kernel W v) f x = (b/a) * f x := by
    calc
      _ = (evolve W w x) / (a*v x) := by
        unfold evolve
        rw [div_eq_mul_inv, sum_mul]
        refine sum_congr rfl fun y _ => ?_
        rw [kernel, hva]
        have ht := hv x
        have hs := hv y
        unfold f
        field_simp
      _ = _ := by rw [hwb]; unfold f; field_simp
  obtain ⟨i, _, hi⟩ := exists_min_image univ f univ_nonempty
  have hf (x : α) : 0 < f x := div_pos (hw x) (hv x)
  have hmin : f i ≤ b/a * f i := by
    rw [← he]
    calc
      _ = ∑ y, kernel W v i y * f i := by rw [← sum_mul, h1, one_mul]
      _ ≤ _ := sum_le_sum fun y hy => mul_le_mul_of_nonneg_left
        (hi y hy) (hk i y).le
  have hr : 1 ≤ b/a := le_of_mul_le_mul_right ((one_mul _).le.trans hmin) (hf i)
  have hc (x : α) : f x = f o := by
    by_contra hx
    exact not_lt_of_ge hr (eigen_lt_one hk h1 ⟨x,o,hx⟩ he)
  have hm : b/a * f o = f o := by
    rw [← he]
    unfold evolve
    simp_rw [hc]
    rw [← sum_mul, h1, one_mul]
  have hab : a = b := by
    have hd : b/a = 1 := mul_right_cancel₀ (hf o).ne' (hm.trans (one_mul _).symm)
    exact ((div_eq_one_iff_eq ha.ne').mp hd).symm
  refine ⟨hab, ?_⟩
  funext x y
  have hy : w y = f o * v y := (div_eq_iff (hv y).ne').mp (hc y)
  have hx : w x = f o * v x := (div_eq_iff (hv x).ne').mp (hc x)
  unfold kernel
  rw [hva, hwb, ← hab, hy, hx]
  have ht := hf o
  have hs := hv x
  field_simp

end Perron

variable {n : ℕ} [NeZero n] {κ h : ℝ}

def IsingTransition (n : ℕ) [NeZero n] (κ h : ℝ) (w : Fn (Mom n)) :=
  transition (step (square n) κ h) w

theorem operator_of_perron (hn : 3 ≤ n) {p : ℝ}
    (hr : Regime p (bond κ) (activity κ h)) {w : Fn (Mom n)} {lam : ℝ}
    (hw : ∀ x, 0 < w x) (he : ∀ x, evolve (step (square n) κ h) w x = lam*w x) :
    Perturbs (IsingTransition n κ h w) (proj (Mom n) p)
      (lead p (bond κ) (activity κ h)) (err p (bond κ) (activity κ h)) := by
  obtain ⟨v,a,hv,ha,hva,H⟩ := ising_operator n hn hr
  have eq := (perron_unique (W := step (square n) κ h) ∅ (fun _ _ => Real.exp_pos _) hv hw ha hva he).2
  unfold IsingTransition transition read
  rw [← eq]
  exact H

/-- The weak-coupling area-independent estimate for all h ≥ 0. -/
theorem weak_operator (hn : 3 ≤ n) (hκ : 0 < κ) (ht : κ < couplingCut) (hh : 0 ≤ h) :
    let p := base (activity κ h)
    let u := bond κ
    let z := activity κ h
    18 * err p u z < lead p u z ∧
    ∃ (w : Fn (Mom n)) (lam : ℝ), (∀ x, 0 < w x) ∧ 0 < lam ∧
      (∀ x, evolve (step (square n) κ h) w x = lam * w x) ∧
      Perturbs (IsingTransition n κ h w) (proj (Mom n) p) (lead p u z) (err p u z) :=
  ⟨(weak_region hκ ht hh).strict, ising_operator n hn (weak_region hκ ht hh)⟩

/-- The high-field area-independent estimate at each fixed κ > 0. -/
theorem strong_operator (hn : 3 ≤ n) (hκ : 0 < κ) (hh : fieldCut κ ≤ h) :
    let u := bond κ
    let z := activity κ h
    18 * err 0 u z < lead 0 u z ∧
    ∃ (w : Fn (Mom n)) (lam : ℝ), (∀ x, 0 < w x) ∧ 0 < lam ∧
      (∀ x, evolve (step (square n) κ h) w x = lam * w x) ∧
      Perturbs (IsingTransition n κ h w) (proj (Mom n) 0) (lead 0 u z) (err 0 u z) :=
  ⟨(high_field_region hκ hh).strict, ising_operator n hn (high_field_region hκ hh)⟩

/-- The separation conclusion for the actual ±1 transfer, with an
arbitrary normalization of the positive eigenvector. -/
theorem band_of_perron (hn : 3 ≤ n) {p : ℝ}
    (hr : Regime p (bond κ) (activity κ h)) {w : Fn (Mom n)} {lam : ℝ}
    (hw : ∀ x, 0 < w x) (he : ∀ x, evolve (step (square n) κ h) w x = lam*w x)
    {S : Spectrum n} (D : Decomposition S (IsingTransition n κ h w)) :
    Separated S (lead p (bond κ) (activity κ h)) (err p (bond κ) (activity κ h)) :=
  layer_separation D hr (operator_of_perron hn hr hw he)


/-- Import the asymptotic pressure implication from Band.lean. The
remaining hypotheses are the eigensystem realization, short trace,
mass comparison, trace identity and the third-rule error. -/
theorem pressure_from_ising {p : ℝ} (hr : Regime p (bond κ) (activity κ h))
    {S : ∀ n, Spectrum n} {j : ℕ → ℕ} {m A δ C bulk : ℝ} {cube cyl : ℕ → ℝ}
    (hm : 0 < m) (hA : 0 < A) (hd : 0 < δ) (hc : 0 ≤ C)
    (hD : ∀ (k : ℕ) [NeZero k], 3 ≤ k →
      ∃ (v : Fn (Mom k)) (lam : ℝ),
        (∀ x, 0 < v x) ∧ (∀ x, evolve (step (square k) κ h) v x = lam*v x) ∧
        Nonempty (Decomposition (S k) (IsingTransition k κ h v)))
    (hj : ∀ᶠ k : ℕ in atTop, (j k : ℝ) ≤ A * Real.log k)
    (hs : ∀ᶠ k in atTop, (S k).trace (j k) ≤ 1)
    (hgap : ∀ d : ℝ, 0 < d → ∀ᶠ k in atTop, (S k).Gap (m-d))
    (htrace : ∀ᶠ k : ℕ in atTop, (k : ℝ)^3 * (cube k - cyl k) = Real.log (1 + (S k).trace k))
    (hthird : ∀ᶠ k : ℕ in atTop, |(k : ℝ)^3 * (cube k - bulk) - 3 * (S k).winding| ≤
      C * rate (m+δ) k) :
    ∃ Δ : ℝ, 0 < Δ ∧ ((fun k => estimate (S k) (cyl k) - bulk) =O[atTop]
      (fun k => rate (m+Δ) k / (k : ℝ)^3)) := by
  have hsep : ∀ᶠ k in atTop, Separated (S k)
      (lead p (bond κ) (activity κ h)) (err p (bond κ) (activity κ h)) := by
    filter_upwards [eventually_ge_atTop 3] with k hk
    let _ : NeZero k := ⟨by omega⟩
    obtain ⟨v,lam,hv,he,⟨D⟩⟩ := hD k hk
    exact band_of_perron hk hr hv he D
  have he : 0 ≤ err p (bond κ) (activity κ h) := by unfold err; positivity
  exact estimator_of_separation hm (by linarith [hr.strict] :
    6*err p (bond κ) (activity κ h) < lead p (bond κ) (activity κ h))
    hA hd hc hj hs hgap hsep htrace hthird

end Spin

#print axioms Spin.perron_unique
#print axioms Spin.operator_of_perron
#print axioms Spin.weak_operator
#print axioms Spin.strong_operator
#print axioms Spin.band_of_perron
#print axioms Spin.pressure_from_ising
