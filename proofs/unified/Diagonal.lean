import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Counting diagonal winding on the cube and its double cover

Sections 3.4 and 3.5 of the unified manuscript. These are scalar implications.
The finite graph cover identities, spectral estimates, geometric estimates on
exceptional events and probabilities of lifted tubes are hypotheses here.
No statement constructs a Gibbs law or establishes those hypotheses.
The common error envelope below is in units of probability, i.e. pressures
are multiplied by the volume of the base cube before estimating errors.
-/

open Filter Topology Asymptotics
noncomputable section
namespace IsingDiagonal

/-! A cycle type is represented by its three seam parities.
The list of types is allowed to contain zero cycles as well as a single
nonzero direction, repeated any number of times. Exclusion of other
configurations at the relevant precision is a geometric input. -/

abbrev Bits := Bool × Bool × Bool

def zeroBits : Bits := (false, false, false)

def flags (x : Bits) : Bool × Bool × Bool × Bool :=
  (x.1, x.2.1, x.2.2, xor (xor x.1 x.2.1) x.2.2)

def detect : List Bits → Bool × Bool × Bool × Bool
  | [] => flags zeroBits
  | x :: xs =>
    let a := flags x
    let b := detect xs
    (a.1 || b.1, a.2.1 || b.2.1, a.2.2.1 || b.2.2.1, a.2.2.2 || b.2.2.2)

theorem detect_type (v : Bits) (xs : List Bits)
    (ht : ∀ x ∈ xs, x = zeroBits ∨ x = v) :
    detect xs = if v ∈ xs then flags v else flags zeroBits := by
  induction xs with
  | nil => simp [detect]
  | cons x xs ih =>
    have ih' := ih (fun y hy => ht y (List.mem_cons_of_mem x hy))
    rw [detect, ih']
    rcases ht x List.mem_cons_self with h | h <;> subst x <;>
      by_cases hv : v ∈ xs <;> rcases v with ⟨a,b,c⟩ <;>
      cases a <;> cases b <;> cases c <;>
      simp [flags, zeroBits, hv]

def bit (u : Bool) : ℝ := if u then 1 else 0

/-- Pointwise classification for a single type other than the body diagonal.
D is one for a face diagonal and zero otherwise. The first three bits are
individual seam indicators. The fourth tests the total parity of a cycle. -/
theorem parity_counts (v : Bits) (h : v ≠ (true,true,true)) :
    let f := flags v
    let A := bit f.1 + bit f.2.1 + bit f.2.2.1
    let U := bit (f.1 || f.2.1 || f.2.2.1)
    let T := bit f.2.2.2
    let D := bit ((f.1 && f.2.1) || (f.1 && f.2.2.1) || (f.2.1 && f.2.2.1))
    A - T = 2*D ∧ U - T = D ∧ A - U = D := by
  rcases v with ⟨a,b,c⟩
  cases a <;> cases b <;> cases c <;> norm_num [flags, bit] at *

/-- For arbitrary cycle sets, a total odd crossing always hits an axis.
The converse can fail, as for a single face diagonal. -/
theorem total_implies_union (xs : List Bits) :
    let f := detect xs
    f.2.2.2 = true → (f.1 || f.2.1 || f.2.2.1) = true := by
  induction xs with
  | nil => simp [detect, zeroBits, flags]
  | cons x xs ih =>
    rcases x with ⟨a,b,c⟩
    cases a <;> cases b <;> cases c <;>
      simp [detect, flags] at *
    tauto

def cost (q : ℝ) := -Real.log (1-q)

/-- Replacing minus log of a no-event probability by the event probability
costs at most twice its square on the stated interval. -/
theorem log_error {q : ℝ} (_h0 : 0 ≤ q) (h1 : q ≤ 1/2) :
    |cost q - q| ≤ 2*q^2 := by
  have hx : 0 < 1-q := by linarith
  have hlo := Real.log_le_sub_one_of_pos hx
  have hhi := Real.log_le_sub_one_of_pos (inv_pos.mpr hx)
  rw [Real.log_inv] at hhi
  have hu : (1-q)⁻¹ ≤ 1 + q + 2*q^2 := by
    rw [inv_le_iff_one_le_mul₀ hx]
    nlinarith [mul_nonneg (sq_nonneg q) (show 0 ≤ 1-2*q by linarith)]
  unfold cost
  rw [abs_le]
  constructor <;> nlinarith [sq_nonneg q]

structure Box where
  V : ℝ
  cube : ℝ
  long : ℝ
  fcc : ℝ
  mid : ℝ
  twice : ℝ
  cyl : ℝ
  bulk : ℝ
  axis : ℝ
  total : ℝ
  union : ℝ
  step0 : ℝ
  step1 : ℝ
  diag0 : ℝ
  diag1 : ℝ

namespace Box

def hat (x : Box) := 3*x.long - 2*x.cube
def avg (x : Box) := (x.fcc + x.hat)/2
def miss (x : Box) := x.union - x.total
def diag (x : Box) := x.diag0 + x.diag1
def old (x : Box) := x.cyl - x.union/(3*x.V)
def plus (x : Box) := x.cyl - (x.union+x.total)/(6*x.V)

/-- Four two-sheet identities. The last two have base volumes 2V and 4V. -/
structure Covers (x : Box) : Prop where
  axis : 2*x.V*(x.cube - x.long) = cost x.axis
  total : 2*x.V*(x.cube - x.fcc) = cost x.total
  step0 : 4*x.V*(x.fcc - x.mid) = cost x.step0
  step1 : 8*x.V*(x.mid - x.twice) = cost x.step1

variable {x : Box} {e : ℝ}

/-- A convenient common envelope for the assumed errors on the probability
scale. diag0 and diag1 are the sums on the cube from the two groups of
directions in the tower. -/
structure Inputs (x : Box) (e : ℝ) : Prop extends Covers x where
  volume : 0 < x.V
  wind : ∀ q ∈ [x.axis, x.total, x.step0, x.step1], 0 ≤ q ∧ q ≤ 1/2 ∧ q^2 ≤ e
  lift0 : |x.step0 - 2*x.diag0| ≤ e
  lift1 : |x.step1 - 4*x.diag1| ≤ e
  terminal : |x.V*(x.twice-x.bulk)| ≤ e
  diagonal : |3*x.axis - x.total - 2*x.diag| ≤ e
  missed : |x.miss - x.diag| ≤ e
  overlaps : |3*x.axis - x.union - x.miss| ≤ e
  long_cyl : |2*x.V*(x.long - x.cyl)| ≤ e

theorem linearize (h : Inputs x e) {q : ℝ}
    (hq : q ∈ [x.axis, x.total, x.step0, x.step1]) :
    |cost q-q| ≤ 2*e := by
  obtain ⟨a,b,c⟩ := h.wind q hq
  exact (log_error a b).trans (by linarith)

theorem nonneg (h : Inputs x e) : 0 ≤ e :=
  (abs_nonneg _).trans h.terminal

/-- The lifting multiplicities 2 and 4 cancel the two cover indices. -/
theorem tower (h : Inputs x e) : |2*x.V*(x.fcc-x.bulk) - x.diag| ≤ 5*e := by
  obtain ⟨l₀,u₀⟩ := abs_le.mp (linearize h (q:=x.step0) (by simp))
  obtain ⟨l₁,u₁⟩ := abs_le.mp (linearize h (q:=x.step1) (by simp))
  obtain ⟨a,b⟩ := abs_le.mp h.lift0
  obtain ⟨c,d⟩ := abs_le.mp h.lift1
  obtain ⟨f,g⟩ := abs_le.mp h.terminal
  unfold diag
  rw [abs_le]
  constructor <;> linarith [h.step0,h.step1,nonneg h]

/-- One cube, compared with the rectangular estimate and the cover. -/
theorem first_diagonal (h : Inputs x e) :
    |x.V*(x.fcc-x.hat) - x.diag| ≤ 5*e := by
  obtain ⟨l₀,u₀⟩ := abs_le.mp (linearize h (q:=x.axis) (by simp))
  obtain ⟨l₁,u₁⟩ := abs_le.mp (linearize h (q:=x.total) (by simp))
  obtain ⟨a,b⟩ := abs_le.mp h.diagonal
  unfold hat
  rw [abs_le]
  constructor <;> linarith [h.axis,h.total,nonneg h]

theorem cancellation (h : Inputs x e) :
    |x.avg - x.bulk| ≤ 5*e/x.V := by
  obtain ⟨a,b⟩ := abs_le.mp (tower h)
  obtain ⟨c,d⟩ := abs_le.mp (first_diagonal h)
  unfold avg
  rw [le_div_iff₀ h.volume, ← abs_of_pos h.volume, ← abs_mul, abs_le]
  constructor <;> linarith

theorem opposite_signs (h : Inputs x e) (hg : 15*e < x.diag) :
    x.hat < x.bulk ∧ x.bulk < x.fcc := by
  obtain ⟨a,b⟩ := abs_le.mp (tower h)
  obtain ⟨c,d⟩ := abs_le.mp (first_diagonal h)
  constructor
  · exact (mul_lt_mul_iff_right₀ h.volume).mp (by linarith)
  · exact (mul_lt_mul_iff_right₀ h.volume).mp (by linarith [nonneg h])

theorem discrepancy (hc : x.bulk < x.cube) :
    (x.cube-x.long)/(x.cube-x.bulk) - 1/3 =
      (x.bulk-x.hat)/(3*(x.cube-x.bulk)) := by
  have ht := sub_pos.mpr hc
  unfold hat
  field_simp
  ring

theorem share_above_third (h : Inputs x e) (hg : 15*e < x.diag)
    (hc : x.bulk < x.cube) :
    1/3 < (x.cube-x.long)/(x.cube-x.bulk) := by
  apply sub_pos.mp
  rw [discrepancy hc]
  exact div_pos (sub_pos.mpr (opposite_signs h hg).1)
    (mul_pos (by norm_num) (sub_pos.mpr hc))

/-- The probability left out by testing total parity estimates the cover excess. -/
theorem missed_probability (h : Inputs x e) :
    |2*x.V*(x.fcc-x.bulk) - x.miss| ≤ 6*e := by
  obtain ⟨a,b⟩ := abs_le.mp (tower h)
  obtain ⟨c,d⟩ := abs_le.mp h.missed
  rw [abs_le]
  constructor <;> linarith

theorem union_error (h : Inputs x e) :
    |2*x.V*(x.cube-x.bulk) - x.union| ≤ 8*e := by
  obtain ⟨a,b⟩ := abs_le.mp (missed_probability h)
  obtain ⟨c,d⟩ := abs_le.mp (linearize h (q:=x.total) (by simp))
  unfold miss at a b
  rw [abs_le]
  constructor <;> linarith [h.total]

theorem cylinder_drop (h : Inputs x e) :
    |2*x.V*(x.cube-x.cyl) - x.axis| ≤ 3*e := by
  obtain ⟨a,b⟩ := abs_le.mp h.long_cyl
  obtain ⟨c,d⟩ := abs_le.mp (linearize h (q:=x.axis) (by simp))
  rw [abs_le]
  constructor <;> linarith [h.axis]

theorem count_error (h : Inputs x e) :
    |6*x.V*(x.cyl-x.bulk) - (x.union+x.total)| ≤ 34*e := by
  obtain ⟨a,b⟩ := abs_le.mp (union_error h)
  obtain ⟨c,d⟩ := abs_le.mp (cylinder_drop h)
  obtain ⟨f,g⟩ := abs_le.mp h.overlaps
  unfold miss at f g
  rw [abs_le]
  constructor <;> linarith

theorem plus_error (h : Inputs x e) :
    |x.plus-x.bulk| ≤ 34*e/(6*x.V) := by
  have hv : 0 < 6*x.V := mul_pos (by norm_num) h.volume
  have id : x.plus-x.bulk =
      (6*x.V*(x.cyl-x.bulk)-(x.union+x.total))/(6*x.V) := by
    have := h.volume
    unfold plus
    field_simp
    ring
  rw [id, abs_div, abs_of_pos hv]
  exact div_le_div_of_nonneg_right (count_error h) hv.le

theorem paired_shift (x : Box) :
    x.plus - x.old = x.miss/(6*x.V) := by
  unfold plus old miss
  ring

theorem old_bias (h : Inputs x e) :
    |x.old-x.bulk+x.miss/(6*x.V)| ≤ 34*e/(6*x.V) := by
  rw [← paired_shift]
  convert plus_error h using 2
  ring

theorem old_below_bulk (h : Inputs x e) (hg : 34*e < x.miss) :
    x.old < x.bulk := by
  have hv : 0 < 6*x.V := mul_pos (by norm_num) h.volume
  have hh := (abs_le.mp (old_bias h)).2
  linarith [div_lt_div_of_pos_right hg hv]

end Box

variable {ι : Type*} {l : Filter ι} {x : ι → Box} {e n : ι → ℝ}

/-- Exponential probability errors imply both pressure error bounds, with
the factor of inverse base volume retained. -/
theorem exponential_errors {C d η : ℝ}
    (hi : ∀ᶠ i in l, (x i).Inputs (e i))
    (he : ∀ᶠ i in l, e i ≤ C * Real.exp (-(d+η)*n i)) :
    ((fun i => (x i).avg - (x i).bulk) =O[l]
        (fun i => Real.exp (-(d+η)*n i) / (x i).V)) ∧
    ((fun i => (x i).plus - (x i).bulk) =O[l]
        (fun i => Real.exp (-(d+η)*n i) / (x i).V)) := by
  constructor
  · apply IsBigO.of_bound (5*C)
    filter_upwards [hi,he] with i h h'
    simp only [Real.norm_eq_abs, abs_of_pos (div_pos (Real.exp_pos _) h.volume)]
    refine (Box.cancellation h).trans ?_
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by linarith) h.volume.le
  · apply IsBigO.of_bound (34*C/6)
    filter_upwards [hi,he] with i h h'
    simp only [Real.norm_eq_abs, abs_of_pos (div_pos (Real.exp_pos _) h.volume)]
    refine (Box.plus_error h).trans ?_
    rw [show 34*C/6 * (Real.exp (-(d+η)*n i) / (x i).V) =
      (34*C*Real.exp (-(d+η)*n i))/(6*(x i).V) by ring]
    exact div_le_div_of_nonneg_right (by linarith) (mul_nonneg (by norm_num) h.volume.le)

/-- A positive gap between the assumed lower and upper exponential rates
eventually makes the rectangular estimate and the original linear estimate
underestimate the bulk pressure. -/
theorem eventual_signs {C d η δ : ℝ}
    (hn : Tendsto n l atTop) (hgap : δ < η)
    (hi : ∀ᶠ i in l, (x i).Inputs (e i))
    (he : ∀ᶠ i in l, e i ≤ C * Real.exp (-(d+η)*n i))
    (hd : ∀ᶠ i in l, Real.exp (-(d+δ)*n i) ≤ (x i).diag) :
    ∀ᶠ i in l, (x i).hat < (x i).bulk ∧ (x i).bulk < (x i).fcc ∧
      (x i).old < (x i).bulk := by
  have ht := (Real.tendsto_exp_neg_atTop_nhds_zero.comp
    (hn.const_mul_atTop (sub_pos.mpr hgap))).const_mul (35*C)
  rw [mul_zero] at ht
  filter_upwards [hi,he,hd,ht.eventually (gt_mem_nhds zero_lt_one)] with i h hu hl hr
  have hsmall : 35 * e i < (x i).diag := by
    refine lt_of_lt_of_le ?_ hl
    have hratio : (35*C*Real.exp (-(d+η)*n i)) / Real.exp (-(d+δ)*n i) < 1 := by
      rw [mul_div_assoc, ← Real.exp_sub,
        show -(d+η)*n i - -(d+δ)*n i = -((η-δ)*n i) by ring]
      exact hr
    have hlt := (div_lt_one (Real.exp_pos _)).mp hratio
    linarith
  have hsgn := Box.opposite_signs h (by linarith [Box.nonneg h])
  exact ⟨hsgn.1, hsgn.2, Box.old_below_bulk h (by linarith [(abs_le.mp h.missed).1])⟩

end IsingDiagonal

#print axioms IsingDiagonal.detect_type
#print axioms IsingDiagonal.parity_counts
#print axioms IsingDiagonal.total_implies_union
#print axioms IsingDiagonal.log_error
#print axioms IsingDiagonal.Box.tower
#print axioms IsingDiagonal.Box.first_diagonal
#print axioms IsingDiagonal.Box.cancellation
#print axioms IsingDiagonal.Box.opposite_signs
#print axioms IsingDiagonal.Box.discrepancy
#print axioms IsingDiagonal.Box.share_above_third
#print axioms IsingDiagonal.Box.missed_probability
#print axioms IsingDiagonal.Box.union_error
#print axioms IsingDiagonal.Box.cylinder_drop
#print axioms IsingDiagonal.Box.count_error
#print axioms IsingDiagonal.Box.plus_error
#print axioms IsingDiagonal.Box.paired_shift
#print axioms IsingDiagonal.Box.old_bias
#print axioms IsingDiagonal.Box.old_below_bulk
#print axioms IsingDiagonal.exponential_errors
#print axioms IsingDiagonal.eventual_signs
