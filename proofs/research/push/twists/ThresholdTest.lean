import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
Scalar part of the three-direction doubling bound.
The Ising identities and the phase criterion are external to this module.
-/
namespace TwistTest
noncomputable section

def gain (x : ℝ) := 1 + 2*x^2/(1-2*x)
def cross (x y : ℝ) := 2*y*(1-y)*gain x

theorem gain_order {x a : ℝ} (hx : 0 ≤ x) (h : x ≤ a) (ha : a < 1/2) :
    gain x ≤ gain a := by
  unfold gain
  have hd : 0 < 1-2*a := by linarith
  apply add_le_add (le_refl _)
  have ha0 := hx.trans h
  have he : 0 < 1-2*x := by linarith
  rw [div_le_div_iff₀ he hd]
  exact mul_le_mul (by nlinarith) (by linarith) hd.le (by positivity)

theorem cross_order {x y a : ℝ} (hx : 0 ≤ x) (_hy : 0 ≤ y)
    (h : x ≤ a) (k : y ≤ a) (ha : a < 1/2) :
    cross x y ≤ cross a a := by
  have hpos : 0 < 1-2*x := by linarith
  have hn : 0 ≤ gain x := by unfold gain; positivity
  have ht : 0 ≤ 1-a := by linarith
  have ha0 := hx.trans h
  have hb : 2*y*(1-y) ≤ 2*a*(1-a) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr k) (show 0 ≤ 1-y-a by linarith)]
  exact mul_le_mul hb (gain_order hx h ha) hn (by positivity)

theorem cross_linear {x y a : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : x ≤ a) (ha : a < 1/2) :
    cross x y ≤ 2*y*gain a := by
  have hpos : 0 < 1-2*x := by linarith
  have hn : 0 ≤ gain x := by unfold gain; positivity
  exact mul_le_mul (by nlinarith) (gain_order hx h ha) hn (by positivity)


theorem twice_transverse {x y z b c f : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hb : 0 ≤ b) (hc : 0 ≤ c)
    (xq : x ≤ 1/10) (yq : y ≤ 1/10) (zq : z ≤ 1/10)
    (h1 : b ≤ cross x y) (h2 : c ≤ cross x z) (h3 : f ≤ cross b c) :
    b ≤ 185/1000 ∧ f ≤ 334/1000 := by
  have hb' : b ≤ 1845/10000 :=
    (h1.trans (cross_order hx hy xq yq (by norm_num))).trans (by norm_num [cross, gain])
  have hc' : c ≤ 1845/10000 :=
    (h2.trans (cross_order hx hz xq zq (by norm_num))).trans (by norm_num [cross, gain])
  exact ⟨by linarith, (h3.trans (cross_order hb hc hb' hc' (by norm_num))).trans
    (by norm_num [cross, gain])⟩

theorem contraction {x y z a b c d f target q : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) (hf : 0 ≤ f)
    (xq : x ≤ q) (yq : y ≤ q) (zq : z ≤ q) (hq : q ≤ 1/10)
    (a1 : a ≤ x^2/(1-2*x)) (b1 : b ≤ cross x y) (c1 : c ≤ cross x z)
    (a2 : d ≤ cross b a) (c2 : f ≤ cross b c)
    (a3 : target ≤ cross f d) :
    target ≤ 19/2*q^2 ∧ target ≤ 19/20*q := by
  obtain ⟨b',f'⟩ := twice_transverse hx hy hz hb hc
    (xq.trans hq) (yq.trans hq) (zq.trans hq) b1 c1 c2
  have ha' : a ≤ 5/4*q^2 := by
    have h : 0 < 1-2*x := by linarith
    refine a1.trans ((div_le_iff₀ h).mpr ?_)
    nlinarith [mul_nonneg (sq_nonneg q) (show 0 ≤ 1/10-x by linarith)]

  have hd' : d ≤ 278/100*q^2 := by
    have h := a2.trans (cross_linear hb ha b' (by norm_num))
    norm_num [gain] at h
    linarith [sq_nonneg q]
  have result : target ≤ 19/2*q^2 := by
    have h := a3.trans (cross_linear hf hd f' (by norm_num))
    norm_num [gain] at h
    linarith [sq_nonneg q]
  exact ⟨result, by nlinarith [mul_nonneg (hx.trans xq) (sub_nonneg.mpr hq)]⟩

end
end TwistTest

#print axioms TwistTest.gain_order
#print axioms TwistTest.cross_order
#print axioms TwistTest.cross_linear
#print axioms TwistTest.twice_transverse
#print axioms TwistTest.contraction
