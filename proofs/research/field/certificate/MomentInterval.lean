import FieldBand

/-!
Enclose the largest centered eigenvalue in each sector using only the
unnormalized trace powers at n, 2n and 4n, with no Perron root input
in the definitions of the endpoints.
-/
noncomputable section
open Real Finset IsingBand FieldBand
open scoped Classical
namespace MomentInterval

def lo (u v : ℝ) := √(v/u)
def hi (v : ℝ) := √(√v)
def sUpper (p u v d : ℝ) := p/lo u v - d
def tLower (q v d : ℝ) := max 0 (q/(hi v)^2-d)
def bottom (p q u v d : ℝ) := tLower q v d / sUpper p u v d
def top (p q u v d : ℝ) := min (sUpper p u v d) (√(q/(lo u v)^2-d))

theorem perron {x u v : ℝ} (hx : 0 < x) (hu : 0 < u)
    (hmin : x^4 ≤ v) (hmax : v ≤ x^2*u) :
    0 < lo u v ∧ lo u v ≤ x ∧ x ≤ hi v := by
  have hv := lt_of_lt_of_le (pow_pos hx 4) hmin
  refine ⟨sqrt_pos_of_pos (div_pos hv hu), ?_, ?_⟩
  · exact (sqrt_le_iff.mpr ⟨hx.le,(div_le_iff₀ hu).mpr hmax⟩)
  · apply le_sqrt_of_sq_le
    apply le_sqrt_of_sq_le
    convert hmin using 1
    ring

theorem bounds {x a s t p q u v d : ℝ}
    (hx : 0 < x) (hu : 0 < u) (hmin : x^4 ≤ v) (hmax : v ≤ x^2*u)
    (ha : 0 ≤ a) (hd : 0 ≤ d) (hs : a ≤ s) (ht : a^2 ≤ t) (ht' : t ≤ a*s)
    (hp : p = x*(s+d)) (hq : q = x^2*(t+d)) :
    bottom p q u v d ≤ a ∧ a ≤ top p q u v d := by
  obtain ⟨hl,hlx,hxu⟩ := perron hx hu hmin hmax
  have he : 0 ≤ t := (sq_nonneg a).trans ht
  have hs' : 0 ≤ s := ha.trans hs
  have hb : s ≤ sUpper p u v d := by
    rw [sUpper, le_sub_iff_add_le,le_div_iff₀ hl,hp,mul_comm]
    exact mul_le_mul_of_nonneg_right hlx (add_nonneg hs' hd)
  have hc : tLower q v d ≤ t := by
    rw [tLower,max_le_iff,sub_le_iff_le_add,div_le_iff₀ (pow_pos (hx.trans_le hxu) _),hq,
      mul_comm (t+d)]
    exact ⟨he,mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hx.le hxu _) (add_nonneg he hd)⟩
  refine ⟨?_,le_min (hs.trans hb) ?_⟩
  · rcases (hs'.trans hb).eq_or_lt with hz|hz
    · rw [bottom, ← hz, div_zero]; exact ha
    · exact (div_le_iff₀ hz).mpr (hc.trans (ht'.trans (mul_le_mul_of_nonneg_left hb ha)))
  · apply le_sqrt_of_sq_le
    apply ht.trans
    rw [le_sub_iff_add_le,le_div_iff₀ (pow_pos hl _),hq,mul_comm]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hl.le hlx _) (add_nonneg he hd)

variable {n : ℕ} (S : Spectrum n)

theorem square_max (q : Mom n) :
    (S.rho q ^ n)^2 ≤ moment S q (2*n) := by
  rw [← pow_mul, mul_comm n]
  exact single_le_sum (f := fun i => S.val i^(2*n))
    (fun i hi => pow_nonneg (S.nonneg i (mem_filter.mp hi).1) _) (in_sector S q)

theorem decrease (hv : ∀ i ∈ S.modes, S.val i ≤ 1) (q : Mom n) :
    moment S q (4*n) ≤ moment S q (2*n) := by
  apply sum_le_sum
  intro i hi
  have h := (mem_filter.mp hi).1
  exact pow_le_pow_of_le_one (S.nonneg i h) (hv i h) (by omega)

end MomentInterval
#print axioms MomentInterval.perron
#print axioms MomentInterval.bounds
#print axioms MomentInterval.square_max
#print axioms MomentInterval.decrease
