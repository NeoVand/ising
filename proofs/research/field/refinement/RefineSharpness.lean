import RefineMeasured

/-! Limits of refinements using only two moments. On the quadratic
branch an admissible pair attains the endpoint. In the complementary
region a single raw Perron update can be worse than the original ratio. -/
noncomputable section
open Real
namespace MomentInterval

variable {s t u v : ℝ}

theorem pair_extremum (hs : 0 ≤ s) (ht : t ≤ s^2) (hq : s^2 < 2*t) :
    ∃ a b : ℝ, 0 ≤ b ∧ b ≤ a ∧ a+b = s ∧ a^2+b^2 = t ∧ a = sharp s t := by
  have he : sharp s t = (s + √(2*t-s^2))/2 := by rw [sharp,ite_eq_left hq,quad]
  have hr : √(2*t-s^2) ≤ s := sqrt_le_iff.mpr ⟨hs,by linarith⟩
  refine ⟨sharp s t,s-sharp s t,?_,?_,?_,?_,rfl⟩
  · linarith
  · linarith [sqrt_nonneg (2*t-s^2)]
  · ring
  · rw [he]
    nlinarith only [sq_sqrt (show 0 ≤ 2*t-s^2 by linarith)]

theorem universal_floor (hs : 0 ≤ s) (ht : t ≤ s^2) (hq : s^2 < 2*t)
    {f : ℝ → ℝ → ℝ}
    (valid : ∀ a b, 0 ≤ b → b ≤ a → f (a+b) (a^2+b^2) ≤ a) :
    f s t ≤ sharp s t := by
  obtain ⟨a,b,hb,hab,he,hf,hg⟩ := pair_extremum hs ht hq
  rw [← hg,← he,← hf]
  exact valid _ _ hb hab

theorem four_hi {x : ℝ} (hx : 0 ≤ x) : (hi x)^4 = x := by
  rw [hi,show (4:ℕ)=2*2 by rfl,pow_mul,sq_sqrt (sqrt_nonneg _),sq_sqrt hx]

theorem step_worse_iff (hu : 0 < u) (hv : 0 < v) (hw : v ≤ u^2) :
    step u v (lo u v) < lo u v ↔ 2*v < u^2 := by
  have hl : 0 < lo u v := sqrt_pos_of_pos (div_pos hv hu)
  have hi' : 0 < step u v (lo u v) :=
    sqrt_pos_of_pos (sqrt_pos_of_pos (div_pos hv (by positivity)))
  have h₂ : (lo u v)^2 = v/u := sq_sqrt (div_pos hv hu).le
  have h₄ : (lo u v)^4 = v/(u^2/v) := by
    rw [show (4:ℕ)=2*2 by rfl,pow_mul,h₂]
    field_simp
  have hc : u/(lo u v)^2 = u^2/v := by
    rw [h₂]
    field_simp
  have hy := (le_div_iff₀ hv).mpr (show 1*v ≤ u^2 by simpa using hw)
  rw [← pow_lt_pow_iff_left₀ hi'.le hl.le (show (4:ℕ) ≠ 0 by decide),h₄,step,
    four_hi (div_pos hv (by positivity)).le,hc,div_lt_div_iff₀ (by positivity) (by positivity),
    mul_lt_mul_iff_right₀ hv,← lt_div_iff₀ hv]
  constructor
  · intro h
    by_contra! he
    nlinarith only [h,mul_nonneg (sub_nonneg.mpr hy) (sub_nonneg.mpr he)]
  · intro h
    nlinarith only [mul_pos (sub_pos.mpr (show 1 < u^2/v by linarith)) (sub_pos.mpr h)]

end MomentInterval
#print axioms MomentInterval.pair_extremum
#print axioms MomentInterval.universal_floor
#print axioms MomentInterval.four_hi
#print axioms MomentInterval.step_worse_iff

