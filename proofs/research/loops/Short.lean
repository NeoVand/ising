import SpinTrace

open Finset IsingBand Spin Real
noncomputable section
namespace IsingShort

variable {T : Type} [Fintype T] [DecidableEq T]
  {W : Finset T → Finset T → ℝ} {v : Fn T} {lam : ℝ}

theorem eigen_strip (he : ∀ x, evolve W v x = lam * v x)
    (t : ℕ) (x : Finset T) : ∑ y, strip W t x y * v y = lam^t * v x := by
  induction t generalizing x with
  | zero => simp [strip]
  | succ t ih =>
    simp only [strip, sum_mul, mul_assoc]
    rw [sum_comm]
    simp_rw [← mul_sum, ih]
    calc
      _ = lam^t * (∑ y, W x y * v y) := by
        rw [mul_sum]
        apply sum_congr rfl
        intro y _
        ring
      _ = _ := by rw [← evolve, he, pow_succ]; ring

theorem strip_positive (hp : ∀ x y, 0 < W x y) (t : ℕ) (x y : Finset T) :
    0 < strip W (t+1) x y := by
  induction t generalizing x with
  | zero => simpa [strip] using hp x y
  | succ t ih =>
    rw [strip]
    exact sum_pos (fun i _ => mul_pos (hp x i) (ih i)) univ_nonempty

/-- No factor proportional to the size of the configuration space. -/
theorem by_cross (he : ∀ x, evolve W v x = lam * v x)
    (hl : 0 < lam) (hv : ∀ x, 0 < v x) {t : ℕ} {C : ℝ}
    (cross : ∀ x y, strip W t x x * strip W t ∅ y ≤
      C * strip W t ∅ x * strip W t x y) :
    periodicZ W t ≤ C * lam^t := by
  have one (x : Finset T) : strip W t x x * v ∅ ≤ C * strip W t ∅ x * v x := by
    have r := sum_le_sum (s := univ) (fun y _ => mul_le_mul_of_nonneg_right
      (cross x y) (hv y).le)
    simp only [mul_assoc, ← mul_sum, eigen_strip he] at r
    apply (mul_le_mul_iff_right₀ (pow_pos hl t)).mp
    linarith only [r]
  have s := sum_le_sum (s := univ) (fun x _ => one x)
  simp only [mul_assoc, ← mul_sum, ← sum_mul] at s
  apply (mul_le_mul_iff_left₀ (hv ∅)).mp
  unfold periodicZ
  rw [mul_assoc, ← eigen_strip he]
  exact s

/-- Compare increments for the same endpoint flip at two left boundaries. -/
def increment (W : Finset T → Finset T → ℝ) (t : ℕ)
    (x y : Finset T) (i : T) :=
  log (strip W t x (insert i y)) - log (strip W t x y)

omit [Fintype T] in
theorem telescope {f : Finset T → ℝ} {b : ℝ}
    (hi : ∀ y i, i ∉ y → |f (insert i y) - f y| ≤ b)
    (y : Finset T) : |f y - f ∅| ≤ (y.card : ℝ)*b := by
  induction y using Finset.induction_on with
  | empty => simp
  | @insert i y h ih =>
    rw [card_insert_of_notMem h, Nat.cast_add, Nat.cast_one]
    linarith [abs_sub_le (f (insert i y)) (f y) (f ∅),hi y i h]


theorem short (he : ∀ x, evolve W v x = lam * v x)
    (hl : 0 < lam) (hv : ∀ x, 0 < v x) (hp : ∀ x y, 0 < W x y)
    (t : ℕ) {b : ℝ} (hb : 0 ≤ b)
    (small : 2 * Fintype.card T * b ≤ log 2)
    (hi : ∀ x y i, i ∉ y → |increment W (t+1) x y i -
      increment W (t+1) ∅ y i| ≤ b) :
    periodicZ W (t+1) ≤ 2 * lam^(t+1) := by
  apply by_cross he hl hv
  intro x y
  let f (z : Finset T) := log (strip W (t+1) x z)-log (strip W (t+1) ∅ z)
  have flip (z : Finset T) (i : T) (hi' : i ∉ z) :
      |f (insert i z)-f z| ≤ b := by
    have r := hi x z i hi'
    unfold increment at r
    unfold f
    rwa [sub_sub_sub_comm]
  have bound (z : Finset T) : |f z - f ∅| ≤ Fintype.card T * b :=
    (telescope flip z).trans (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (Finset.card_le_univ z)) hb)
  have logbd : f x - f y ≤ log 2 := by
    linarith [(abs_le.mp (bound x)).2, (abs_le.mp (bound y)).1]
  have pos := strip_positive hp t
  rw [← Real.log_le_log_iff (mul_pos (pos _ _) (pos _ _))
    (mul_pos (mul_pos (by norm_num) (pos _ _)) (pos _ _))]
  rw [log_mul (pos _ _).ne' (pos _ _).ne',
      log_mul (mul_pos (by norm_num) (pos _ _)).ne' (pos _ _).ne',
      log_mul (by norm_num) (pos _ _).ne']
  unfold f at logbd
  linarith only [logbd]

theorem ising_short {n : ℕ} [NeZero n] {κ h p : ℝ}
    (hn : 3 ≤ n) (hr : Regime p (bond κ) (activity κ h))
    (t : ℕ) {b : ℝ} (hb : 0 ≤ b) (small : 2 * (n:ℝ)^2 * b ≤ log 2)
    (hi : ∀ x y i, i ∉ y →
      |increment (step (square n) κ h) (t+1) x y i -
       increment (step (square n) κ h) (t+1) ∅ y i| ≤ b) :
    ∃ S : Spectrum n, Separated S (lead p (bond κ) (activity κ h))
      (err p (bond κ) (activity κ h)) ∧ S.trace (t+1) ≤ 1 := by
  obtain ⟨v,lam,S,V,hv,hl,he,_,hs,ht⟩ := physical_trace hn hr
  refine ⟨S,hs,?_⟩
  have small' : 2 * (Fintype.card (Mom n):ℝ) * b ≤ log 2 := by
    simpa [Mom,sq] using small
  have z := short he hl hv (fun _ _ => exp_pos _) t hb small' hi
  rw [ht,mul_comm (2:ℝ)] at z
  linarith [(mul_le_mul_iff_right₀ (pow_pos hl _)).mp z]

end IsingShort
#print axioms IsingShort.eigen_strip
#print axioms IsingShort.strip_positive
#print axioms IsingShort.by_cross
#print axioms IsingShort.telescope
#print axioms IsingShort.short
#print axioms IsingShort.ising_short

