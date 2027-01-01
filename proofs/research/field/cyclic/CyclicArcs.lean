import CyclicRoot

/-! Four arcs. The error in the cyclic approximation of the exterior
logarithm is exactly three positive mixed differences minus a fourth.
All four involve only pairs of opposite arcs. -/
noncomputable section
open Real Finset
namespace IsingCyclic

variable {V : Type} [DecidableEq V]

def mixed (f : Finset V → ℝ) (S A B : Finset V) :=
  f (S ∪ A ∪ B) - f (S ∪ A) - f (S ∪ B) + f S

def gain (f : Finset V → ℝ) (A B : Finset V) := f (A ∪ B) - f A

def adjacent (f : Finset V → ℝ) (A B C D : Finset V) :=
  gain f A B + gain f B C + gain f C D + gain f D A

theorem four_arcs (f : Finset V → ℝ) (hf : f ∅ = 0) (A B C D : Finset V) :
    f (A ∪ B ∪ C ∪ D) - adjacent f A B C D =
    mixed f (A ∪ C) B D + mixed f B A C + mixed f D A C - mixed f ∅ A C := by
  simp only [mixed,adjacent,gain,union_empty,hf,union_comm,union_left_comm]
  ring

structure Opposite (f : Finset V → ℝ) (A B C D : Finset V) (e : ℝ) : Prop where
  norm : f ∅ = 0
  bd : 0 ≤ mixed f (A ∪ C) B D ∧ mixed f (A ∪ C) B D ≤ e
  acb : 0 ≤ mixed f B A C ∧ mixed f B A C ≤ e
  acd : 0 ≤ mixed f D A C ∧ mixed f D A C ≤ e
  ac : 0 ≤ mixed f ∅ A C ∧ mixed f ∅ A C ≤ e

variable {f : Finset V → ℝ} {A B C D : Finset V} {e : ℝ}

theorem Opposite.error (h : Opposite f A B C D e) :
    -e ≤ f (A ∪ B ∪ C ∪ D) - adjacent f A B C D ∧
    f (A ∪ B ∪ C ∪ D) - adjacent f A B C D ≤ 3*e := by
  rw [four_arcs f h.norm]
  constructor <;> linarith only [h.bd,h.acb,h.acd,h.ac]

/-- The new arc is B, following A. Joint z was assigned to the arc before A.
F is log of the deletion ratio in the bulk chart. The incremental costs
L differ from the full-history increments by at most one suffix error each.
The cumulative endpoints do not require any ordering inside a letter. -/
structure Arc (V : Type) where
  F : Finset V → ℝ
  z : V
  n : ℕ
  sets : ℕ → Finset V
  L : ℕ → ℝ

namespace Arc
variable (a : Arc V)

def total := ∑ i ∈ range a.n, a.L i

structure Local (f : Finset V → ℝ) (A B : Finset V) (e : ℝ) : Prop where
  prev : |f A - a.F A| ≤ e
  both : |f (A ∪ B) - a.F (A ∪ B)| ≤ e
  joint : |mixed a.F A {a.z} B| ≤ e
  start : a.sets 0 = A ∪ {a.z}
  last : a.sets a.n = A ∪ {a.z} ∪ B
  memory : ∀ i < a.n, |a.L i - (a.F (a.sets (i+1)) - a.F (a.sets i))| ≤ e

theorem compare (H : a.Local f A B e) :
    |gain f A B - a.total| ≤ (3+a.n)*e := by
  have aux : |a.total - (a.F (A ∪ {a.z} ∪ B) - a.F (A ∪ {a.z}))| ≤ a.n*e := by
    have hsum := abs_sum_le_sum_abs
      (fun i : ℕ => a.L i - (a.F (a.sets (i+1)) - a.F (a.sets i))) (range a.n)
    rw [sum_sub_distrib,sum_range_sub (fun i => a.F (a.sets i)), H.start, H.last] at hsum
    exact hsum.trans ((sum_le_card_nsmul _ _ _ (fun i hi => H.memory i (mem_range.mp hi))).trans_eq
      (by rw [card_range,nsmul_eq_mul]))
  have hj := abs_le.mp H.joint
  unfold mixed at hj
  unfold gain
  rw [abs_le]
  constructor <;> linarith only [hj, abs_le.mp aux, abs_le.mp H.prev, abs_le.mp H.both]

end Arc

variable {a b c d : Arc V}

def budget (a b c d : Arc V) (e : ℝ) := (15 + a.n + b.n + c.n + d.n)*e

theorem compare_logs (H : Opposite f A B C D e)
    (ha : a.Local f A B e) (hb : b.Local f B C e)
    (hc : c.Local f C D e) (hd : d.Local f D A e) :
    |f (A ∪ B ∪ C ∪ D) - (a.total + b.total + c.total + d.total)| ≤ budget a b c d e := by
  have h := H.error
  unfold adjacent at h
  unfold budget
  rw [abs_le]
  constructor <;> linarith only [H.bd,h,abs_le.mp (a.compare ha), abs_le.mp (b.compare hb),
    abs_le.mp (c.compare hc),abs_le.mp (d.compare hd)]

theorem relative_exp {x y r : ℝ} (h : |x-y| ≤ r) (hr : 2*r ≤ 1) :
    |exp (2*x) - exp (2*y)| ≤ 4*r*exp (2*y) := by
  have hd : |2*(x-y)| ≤ 2*r := by rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]; linarith
  have hi := abs_exp_sub_one_le (hd.trans hr)
  have he : exp (2*x) - exp (2*y) = (exp (2*(x-y))-1) * exp (2*y) := by
    rw [sub_mul,one_mul,← exp_add]
    ring_nf
  rw [he,abs_mul,abs_of_pos (exp_pos _)]
  exact mul_le_mul_of_nonneg_right (by linarith) (exp_pos _).le

/-- Relative error after squaring the exterior ratio. The common factor
K contains the open edge terms and any chosen exponential tilt. -/
theorem compare_weight (H : Opposite f A B C D e)
    (ha : a.Local f A B e) (hb : b.Local f B C e)
    (hc : c.Local f C D e) (hd : d.Local f D A e)
    (ht : 2*budget a b c d e ≤ 1) {K : ℝ} (hK : 0 ≤ K) :
    |K * exp (2*f (A ∪ B ∪ C ∪ D)) - K * exp (2*(a.total+b.total+c.total+d.total))| ≤
    4 * budget a b c d e * (K * exp (2*(a.total+b.total+c.total+d.total))) := by
  rw [← mul_sub,abs_mul,abs_of_nonneg hK,mul_left_comm (4*_) K]
  exact mul_le_mul_of_nonneg_left (relative_exp (compare_logs H ha hb hc hd) ht) hK

end IsingCyclic
#print axioms IsingCyclic.four_arcs
#print axioms IsingCyclic.Opposite.error
#print axioms IsingCyclic.Arc.compare
#print axioms IsingCyclic.compare_logs
#print axioms IsingCyclic.relative_exp
#print axioms IsingCyclic.compare_weight
