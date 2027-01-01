import SpinShift
open Finset IsingBand
noncomputable section
namespace Spin

/-! # Real weighted forms of the physical transition -/

variable {T : Type} [DecidableEq T] [Fintype T]

structure StationaryForm (W : Finset T → Finset T → ℝ) (w μ : Fn T) : Prop where
  pos : ∀ x, 0 < μ x
  prob : ∀ x, ∑ y, kernel W w x y = 1
  balance : ∀ x y, μ x * kernel W w x y = μ y * kernel W w y x
  strict : ∀ f : Fn T, f ≠ 0 →
    0 < ∑ x, μ x * f x * expect W w f x

theorem gas_form (P : Plane T) {u z : ℝ} (hu : 0 < u) (hz : 0 < z)
    {v : Fn T} (hv : ∀ x, 0 < v x) {a : ℝ} (ha : 0 < a)
    (he : ∀ x, evolve (matrix P u z) v x = a*v x) :
    StationaryForm (matrix P u z) v (mass P u z v) := by
  obtain ⟨H⟩ := comparable ∅ (matrix_pos P hu.le hz)
  refine ⟨fun x => mul_pos (matrix_pos _ hu.le hz _ _) (pow_pos (hv _) _),
    kernel_one H hv, gas_balance P u z v he hv, ?_⟩
  intro f hf
  let g := fun x => v x * f x
  have hg : g ≠ 0 := by
    intro hh
    exact hf (funext fun x => (mul_eq_zero.mp (congrFun hh x)).resolve_left (hv x).ne')
  apply pos_of_mul_pos_right _ ha.le
  rw [mul_sum]
  refine lt_of_lt_of_eq (weighted_positive P hu hz hg) (sum_congr rfl fun x _ => ?_)
  have hk : evolve (matrix P u z) g x =
      a * v x * expect (matrix P u z) v f x := by
    change _ = a*v x * ∑ y, kernel (matrix P u z) v x y * f y
    rw [mul_sum]
    refine sum_congr rfl fun y _ => ?_
    rw [kernel, he]
    have hx := hv x
    unfold g
    field_simp
  rw [hk]
  unfold g mass
  ring

variable {W : Finset T → Finset T → ℝ} {w μ : Fn T}

omit [DecidableEq T] in
theorem stationary_integral (H : StationaryForm W w μ) (f : Fn T) :
    (∑ x, μ x * expect W w f x) = ∑ x, μ x * f x := by
  change (∑ x, μ x * ∑ y, kernel W w x y * f y) = _
  simp_rw [mul_sum, ← mul_assoc]
  rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  simp_rw [fun x => H.balance x y, ← sum_mul, ← mul_sum, H.prob, mul_one]

omit [DecidableEq T] in
theorem stationary_symm (H : StationaryForm W w μ) (f g : Fn T) :
    (∑ x, μ x * f x * expect W w g x) = ∑ x, μ x * g x * expect W w f x := by
  change (∑ x, μ x * f x * ∑ y, kernel W w x y * g y) =
    ∑ x, μ x * g x * ∑ y, kernel W w x y * f y
  simp_rw [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun y _ => sum_congr rfl fun x _ => ?_
  linear_combination f x * g y * H.balance x y

theorem ising_form {n : ℕ} [NeZero n] {κ h p : ℝ} (hn : 3 ≤ n)
    (hr : Regime p (bond κ) (activity κ h)) {v : Fn (Mom n)} {lam : ℝ}
    (hv : ∀ x, 0 < v x) (he : ∀ x, evolve (step (square n) κ h) v x = lam*v x) :
    ∃ μ, StationaryForm (step (square n) κ h) v μ := by
  let P := square n
  obtain ⟨q,a,hq,_,ha,heq,_,_⟩ := cylinder_transfer P hr
  let r := fun y => diag κ y * q y
  have hrp (x) : 0 < r x := mul_pos (Real.exp_pos _) (hq _)
  have her (x) : evolve (step P κ h) r x = (baseline (Mom n) κ h * a)*r x := by
    unfold r
    rw [physical_evolve _ (square_degree n hn), heq]
    ring
  have eq := (perron_unique (W := step P κ h) ∅ (fun _ _ => Real.exp_pos _) hrp hv
    (mul_pos (Real.exp_pos _) ha) her he).2
  rw [show kernel (step P κ h) r = kernel (matrix P (bond κ) (activity κ h)) q from
    physical_kernel P (square_degree n hn) _ _ q] at eq
  have G := gas_form P hr.interaction hr.occupied hq ha heq
  refine ⟨_,G.pos,?_,?_,?_⟩
  · rw [← eq]
    exact G.prob
  · rw [← eq]
    exact G.balance
  · intro f hf
    change 0 < ∑ x, _ * evolve (kernel (step P κ h) v) f x
    rw [← eq]
    exact G.strict f hf

theorem packed_centered (H : StationaryForm W w μ) (f : Fn T) :
    ∃! g : Fn T, pack g = pack f ∧ ∑ x, μ x * g x = 0 := by
  let a := (∑ x, μ x * f x) / ∑ x, μ x
  have hu : 0 < ∑ x, μ x := sum_pos (fun x _ => H.pos x) univ_nonempty
  let g := f - K a
  have hg : pack g = pack f := by rw [show g = f - K a from rfl,map_sub,pack_K,sub_zero]
  have hz : ∑ x, μ x * g x = 0 := by
    simp only [g, Pi.sub_apply, K, mul_sub, sum_sub_distrib, ← sum_mul]
    rw [show a = _ / _ from rfl, mul_comm (∑ x, μ x), div_mul_cancel₀ _ hu.ne', sub_self]
  refine ⟨g, ⟨hg,hz⟩, ?_⟩
  rintro j ⟨hj,hjz⟩
  have hh : ∑ x, μ x * (j-g) x = 0 := by
    simp only [Pi.sub_apply,mul_sub,sum_sub_distrib,hjz,hz,sub_zero]
  funext x
  have he (y) : (j-g) y = (j-g) x := by
    have hv := variation (j-g) y x
    rw [map_sub,hj,hg,sub_self,norm_zero] at hv
    exact sub_eq_zero.mp (abs_nonpos_iff.mp (by linarith))
  simp_rw [he, ← sum_mul] at hh
  exact sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left hu.ne')

theorem packed_invariant (H : StationaryForm W w μ) {f : Fn T}
    (hf : ∑ x, μ x * f x = 0) :
    pack (expect W w f) = transition W w (pack f) ∧
      ∑ x, μ x * expect W w f x = 0 :=
  ⟨expect_pack H.prob f,(stationary_integral H f).trans hf⟩

end Spin

#print axioms Spin.gas_form
#print axioms Spin.stationary_integral
#print axioms Spin.stationary_symm
#print axioms Spin.ising_form
#print axioms Spin.packed_centered
#print axioms Spin.packed_invariant
