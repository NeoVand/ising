import MomentSector
import ShiftEnclosure

/-! Quantitative widths, including the zero sector. The final bound
has no reciprocal of a possibly small sector moment. -/
noncomputable section
open Real Finset IsingBand FieldBand
namespace MomentInterval

variable {x a s t d g j p q u v P M G : ℝ}

theorem width_scalar (hs : 0 < s) (hp : s ≤ P)
    (ha : 0 ≤ a) (ht : a^2 ≤ t) (ht' : t ≤ a*s)
    (hj : 0 ≤ j) (hG : 0 ≤ G) (hδ : d*j ≤ s*G)
    (he : t-M ≤ (t+d)*j) :
    P-M/P ≤ 2*(P-s)+2*(s-a)+a*j+G := by
  rw [sub_le_comm,le_div_iff₀ (hs.trans_le hp)]
  have hb : t*j ≤ P*(a*j) := by
    rw [← mul_assoc,mul_comm P]
    exact mul_le_mul_of_nonneg_right (ht'.trans (mul_le_mul_of_nonneg_left hp ha)) hj
  nlinarith only [sq_nonneg (P-a),hb,ht,hδ,he,mul_le_mul_of_nonneg_right hp hG]

theorem width_ratio (hs : 0 < s) (hp : s ≤ P)
    (ha : 0 ≤ a) (ht : a^2 ≤ t) (ht' : t ≤ a*s)
    (hj : 0 ≤ j) (hd : 0 ≤ d) (he : t-M ≤ (t+d)*j) :
    P-M/P ≤ 2*(P-s)+2*(s-a)+(a+d/s)*j := by
  rw [add_mul,←add_assoc]
  exact width_scalar hs hp ha ht ht' hj (by positivity)
    (le_of_eq (by field_simp)) he

theorem perron_error (hx : 0 < x) (hg : 0 ≤ g) (hj : 0 ≤ j) (hjg : j ≤ g)
    (hu : u = x^2*(g+1)) (hv : v = x^4*(j+1)) :
    0 < lo u v ∧ lo u v ≤ x ∧ x ≤ lo u v * (1+g) ∧
    x ≤ hi v ∧ (hi v)^2 ≤ x^2*(1+j) := by
  have hu' : 0 < u := by rw [hu]; positivity
  have hv' : x^4 ≤ v := by rw [hv]; nlinarith [mul_nonneg (pow_nonneg hx.le 4) hj]
  have hw : v ≤ x^2*u := by
    rw [hu,hv]
    nlinarith only [mul_le_mul_of_nonneg_left hjg (pow_nonneg hx.le 4)]
  obtain ⟨hl,hlx,hxu⟩ := perron hx hu' hv' hw
  have hpos := (pow_pos hx 4).trans_le hv'
  refine ⟨hl,hlx,?_,hxu,?_⟩
  · apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,lo,sq_sqrt (div_pos hpos hu').le,div_mul_eq_mul_div,le_div_iff₀ hu',hu]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hv' (sq_nonneg (1+g)))
    nlinarith only [mul_nonneg (pow_nonneg hx.le 4)
      (show 0 ≤ (1+g)^2-(1+g) by nlinarith)]
  · rw [hi,sq_sqrt (sqrt_nonneg _),sqrt_le_iff,hv]
    refine ⟨by positivity,?_⟩
    nlinarith only [mul_nonneg (pow_nonneg hx.le 4)
      (show 0 ≤ (1+j)^2-(1+j) by nlinarith)]

theorem endpoint_error (hx : 0 < x) (hg : 0 ≤ g) (hj : 0 ≤ j) (hjg : j ≤ g)
    (hu : u = x^2*(g+1)) (hv : v = x^4*(j+1))
    (hs : 0 ≤ s) (ht : 0 ≤ t) (hd : 0 ≤ d)
    (hp : p = x*(s+d)) (hq : q = x^2*(t+d)) :
    s ≤ sUpper p u v d ∧ sUpper p u v d - s ≤ (s+d)*g ∧
    t - tLower q v d ≤ (t+d)*j := by
  obtain ⟨hl,hlx,hxl,hxu,hU⟩ := perron_error hx hg hj hjg hu hv
  have hw : (1-j)*(hi v)^2 ≤ x^2 := by
    by_cases hh : 1 ≤ j
    · exact (mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _)).trans (sq_nonneg _)
    nlinarith only [mul_le_mul_of_nonneg_left hU (show 0 ≤ 1-j by linarith),
      mul_nonneg (sq_nonneg x) (sq_nonneg j)]
  refine ⟨?_,?_,?_⟩
  · rw [sUpper,le_sub_iff_add_le,le_div_iff₀ hl,hp,mul_comm]
    exact mul_le_mul_of_nonneg_right hlx (add_nonneg hs hd)
  · rw [sUpper,sub_le_iff_le_add,sub_le_iff_le_add,div_le_iff₀ hl,hp]
    nlinarith only [mul_le_mul_of_nonneg_right hxl (add_nonneg hs hd)]
  · rw [sub_le_comm,tLower]
    apply le_trans _ (le_max_right _ _)
    rw [le_sub_iff_add_le,le_div_iff₀ (pow_pos (hx.trans_le hxu) 2),hq]
    nlinarith only [mul_le_mul_of_nonneg_right hw (add_nonneg ht hd)]

theorem width (hx : 0 < x) (hg : 0 ≤ g) (hj : 0 ≤ j) (hjg : j ≤ g)
    (hu : u = x^2*(g+1)) (hv : v = x^4*(j+1))
    (hs : 0 < s) (ha : 0 ≤ a) (ht : a^2 ≤ t) (ht' : t ≤ a*s)
    (hd : 0 ≤ d) (hδ : d*j ≤ s*(d*g))
    (hp : p = x*(s+d)) (hq : q = x^2*(t+d)) :
    top p q u v d - bottom p q u v d ≤ 2*(s+d)*g+2*(s-a)+a*j+d*g := by
  obtain ⟨h₁,h₂,h₃⟩ := endpoint_error hx hg hj hjg hu hv hs.le
    ((sq_nonneg _).trans ht) hd hp hq
  have hh := width_scalar hs h₁ ha ht ht' hj (mul_nonneg hd hg) hδ h₃
  rw [top,bottom]
  refine (sub_le_sub (min_le_left _ _) le_rfl).trans ?_
  linarith only [hh,h₂]

end MomentInterval
#print axioms MomentInterval.width_scalar
#print axioms MomentInterval.width_ratio
#print axioms MomentInterval.perron_error
#print axioms MomentInterval.endpoint_error
#print axioms MomentInterval.width

namespace MomentInterval
variable {x g j u v : ℝ}

theorem log_width (hx : 0 < x) (hg : 0 ≤ g) (hj : 0 ≤ j) (hjg : j ≤ g)
    (hu : u = x^2*(g+1)) (hv : v = x^4*(j+1)) :
    log (hi v) - log (lo u v) ≤ g + j/2 := by
  obtain ⟨hl,_,hxl,hxu,hU⟩ := perron_error hx hg hj hjg hu hv
  have h₁ := log_le_log hx hxl
  have h₂ := log_le_log (pow_pos (hx.trans_le hxu) 2) hU
  rw [log_mul hl.ne' (show 0 < 1+g by positivity).ne'] at h₁
  rw [log_mul (pow_pos hx _).ne' (show 0 < 1+j by positivity).ne',log_pow,log_pow] at h₂
  push_cast at h₂
  linarith only [h₁,h₂,log_le_sub_one_of_pos (show 0 < 1+g by positivity),
    log_le_sub_one_of_pos (show 0 < 1+j by positivity)]

variable {n : ℕ} [NeZero n] (S : Spectrum n) {lam : ℝ} (hlam : 0 < lam)
    (hv : ∀ i ∈ S.modes, S.val i ≤ 1)

omit [NeZero n] in
theorem moment_square (q : Mom n) (k : ℕ) :
    moment S q (2*k) ≤ (moment S q k)^2 := by
  unfold moment
  rw [sq,sum_mul]
  refine sum_le_sum fun i hi => ?_
  rw [two_mul,pow_add]
  exact mul_le_mul_of_nonneg_left
    (single_le_sum (f:=fun j => S.val j ^ k)
      (fun j hj => pow_nonneg (S.nonneg _ (mem_filter.mp hj).1) _) hi)
    (pow_nonneg (S.nonneg _ (mem_filter.mp hi).1) _)

include hv in
theorem delta_bound (q : Mom n) :
    delta q * moment S 0 (4*n) ≤ moment S q n * (delta q * moment S 0 (2*n)) := by
  by_cases h : q = 0
  · subst q
    simp only [delta,↓reduceIte,one_mul]
    have hh : moment S 0 (2*n) ≤ moment S 0 n := by
      apply sum_le_sum
      intro i hi
      have h := (mem_filter.mp hi).1
      exact pow_le_pow_of_le_one (S.nonneg i h) (hv i h) (by omega)
    have hs := moment_square S 0 (2*n)
    rw [show 2*(2*n) = 4*n by omega,sq] at hs
    exact hs.trans (mul_le_mul_of_nonneg_right hh (mom_nonneg _ _ _))
  · simp [delta,h]

theorem zero_scale (lam : ℝ) (k : ℕ) :
    Z S lam 0 (k*n) = (lam^n)^k * (moment S 0 (k*n) + 1) := by
  simp only [Z,delta,↓reduceIte,← pow_mul,mul_comm n k]

include hlam hv in
theorem sector_width (q : Mom n) (hs : 0 < moment S q n) :
    upper (Z S lam) q - lower (Z S lam) q ≤
      2*(moment S q n+delta q)*moment S 0 (2*n) +
      2*(moment S q n-S.rho q^n)+S.rho q^n*moment S 0 (4*n)+delta q*moment S 0 (2*n) := by
  have ha : 0 ≤ S.rho q^n := pow_nonneg (S.nonneg _ (S.pick_mem q)) _
  refine width (pow_pos hlam n) (mom_nonneg _ _ _) (mom_nonneg _ _ _) (decrease S hv 0)
    (zero_scale S lam 2) (zero_scale S lam 4) hs ha (square_max S q)
    (FieldBand.bound S q) ?_ (delta_bound S hv q) rfl ?_
  · unfold delta; split <;> norm_num
  · rw [Z,mul_comm 2 n,pow_mul]

end MomentInterval
#print axioms MomentInterval.log_width
#print axioms MomentInterval.moment_square
#print axioms MomentInterval.delta_bound
#print axioms MomentInterval.zero_scale
#print axioms MomentInterval.sector_width

namespace MomentInterval
variable {n : ℕ} [NeZero n] (S : Spectrum n) {lam : ℝ} (hlam : 0 < lam)
    (hv : ∀ i ∈ S.modes, S.val i ≤ 1)

def cost (S : Spectrum n) :=
  let g := moment S 0 (2*n)
  let j := moment S 0 (4*n)
  g + j/2 + 4*(S.trace n+1)*g + 4*(S.trace n-S.band n) + 2*S.band n*j + 2*g

include hlam hv in
theorem pressure_width (hs : ∀ q, 0 < moment S q n) :
    ceilingP (Z S lam) - floorP (Z S lam) ≤ cost S / (n:ℝ)^3 := by
  have h₁ := log_width (pow_pos hlam n) (mom_nonneg _ _ _) (mom_nonneg _ _ _)
    (decrease S hv 0) (zero_scale S lam 2) (zero_scale S lam 4)
  have h₂ := sum_le_sum (s:=univ) (fun q _ => sector_width S hlam hv q (hs q))
  have hd : ∑ q : Mom n, delta q = 1 := by simp [delta]
  simp only [sum_add_distrib,sum_sub_distrib,←sum_mul,←mul_sum,hd,
    ←trace_sectors] at h₂
  rw [ceilingP,floorP,←sub_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  unfold cost Spectrum.band
  dsimp only
  linarith only [h₁,h₂]

end MomentInterval

namespace WindingBand
open MomentInterval
variable {n : ℕ} [NeZero n] {κ h lam : ℝ} {S : Spectrum n}

theorem Data.pressure_width (H : Data κ h (physicalGrid n) lam S) :
    ceilingP (measured (n:=n) κ h) - floorP (measured (n:=n) κ h) ≤
      MomentInterval.cost S / (n:ℝ)^3 := by
  rw [H.measured_eq]
  apply MomentInterval.pressure_width S H.pos H.le_one
  intro q
  apply sum_pos _ ⟨S.pick q,in_sector S q⟩
  exact fun i hi => pow_pos (H.interval i (mem_filter.mp hi).1).1 n

end WindingBand
#print axioms MomentInterval.pressure_width
#print axioms WindingBand.Data.pressure_width

namespace WindingBand
open MomentInterval Filter
variable {n : ℕ} [NeZero n] {κ h lam m b : ℝ} {S : Spectrum n}

theorem Conclusion.pressure_width {A : Mom n → ℝ}
    (H : Conclusion κ h b (physicalGrid n) A lam S)
    (ht : S.trace n ≤ 1) (hs : (S.trace n)^2 ≤ rate b n) :
    ceilingP (measured (n:=n) κ h) - floorP (measured (n:=n) κ h) ≤
      22 * rate b n / n := by
  have hn : 1 ≤ (n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have hp : 0 < (n:ℝ) := by linarith
  have h₀ : S.band n ≤ S.trace n := by
    rw [trace_sectors]
    exact sum_le_sum fun q _ => single_le_sum (f:=fun i => S.val i ^ n)
      (fun i hi => pow_nonneg (S.nonneg _ (mem_filter.mp hi).1) _) (in_sector S q)
  have h₁ := (abs_le.mp (add_errors H.first)).2
  rw [←trace_sectors] at h₁
  have h₂ := (abs_le.mp (add_errors H.leading)).1
  change -_ ≤ S.band n - _ at h₂
  have h₃ : moment S 0 (2*n) ≤ rate b n := by
    refine le_trans ?_ ((trace_square S n).trans hs)
    rw [trace_sectors]
    exact single_le_sum (f:=fun q => moment S q (2*n)) (fun i _ => mom_nonneg _ _ _) (mem_univ 0)
  have h₄ := decrease S H.data.le_one 0
  have h₅ := mul_le_mul_of_nonneg_right ht (mom_nonneg S 0 (2*n))
  have h₆ := mul_le_mul_of_nonneg_right (h₀.trans ht) (mom_nonneg S 0 (4*n))
  have h₇ := mul_le_mul_of_nonneg_right (one_le_pow₀ hn (n:=2)) (rate_pos b n).le
  refine H.data.pressure_width.trans ?_
  rw [div_le_iff₀ (pow_pos hp 3)]
  rw [show 22 * rate b n / n * (n:ℝ)^3 = 22*(n:ℝ)^2*rate b n by field_simp]
  unfold MomentInterval.cost
  dsimp only
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,rate_pos b n]

theorem width_from_deficits {L : ∀ n, Mom n → ℝ}
    (hκ : 0 < κ) (hmb : m < b) (hb : b < 2*m)
    (B : Input κ h m b physicalGrid L) :
    ∀ᶠ n : ℕ in atTop, ∀ [NeZero n],
      ceilingP (measured (n:=n) κ h) - floorP (measured (n:=n) κ h) ≤
        22 * rate b n / n := by
  obtain ⟨s,l,H⟩ := from_deficits hκ hmb hb B
  filter_upwards [H,B,IsingTower.absorb (C:=2) (show b/2 < m by linarith) 2] with n h₁ h₂ h₃
  intro _
  have ht : (s n).trace n ≤ rate (b/2) n := by
    rw [trace_sectors]
    have he (q) : moment (s n) q n ≤ 2*rate m n := by
      linarith only [(abs_le.mp (Conclusion.first h₁ q)).2,
        (FourBoxes.band h₂ q).2,rate_anti hmb.le n]
    refine (sum_le_sum (fun i _ => he i)).trans ?_
    rw [sum_const,card_univ,nsmul_eq_mul]
    refine le_trans ?_ h₃
    simp [Mom,sq,IsingTower.scale,rate]
    exact le_of_eq (by ring)
  refine Conclusion.pressure_width h₁ (ht.trans ?_) ?_
  · exact exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity))
  · refine (pow_le_pow_left₀ ((s n).trace_nonneg _) ht 2).trans_eq ?_
    have he := (FieldTower.square (b/2) n).2.symm
    rw [show 2*(b/2)=b by ring] at he
    exact he

end WindingBand
#print axioms WindingBand.Conclusion.pressure_width
#print axioms WindingBand.width_from_deficits

namespace WindingBand
open MomentInterval Filter

/-- The midpoint is a function of finite spin sums alone. Its bulk
guarantee uses the same analytic hypotheses as the band estimator. -/
theorem midpoint_from_deficits {κ h m b : ℝ} {L : ∀ n, Mom n → ℝ}
    (hκ : 0 < κ) (hmb : m < b) (hb : b < 2*m)
    (B : Input κ h m b physicalGrid L) :
    ∀ᶠ n : ℕ in atTop, ∀ [NeZero n],
      |(floorP (measured (n:=n) κ h) + ceilingP (measured (n:=n) κ h))/2 -
        FieldTower.bulk κ h| ≤ 19 * rate b n / n := by
  filter_upwards [bulk_from_deficits hκ hmb hb B,width_from_deficits hκ hmb hb B]
    with n h₁ h₂
  intro inst
  obtain ⟨hl,hu⟩ := h₁
  have hw := @h₂ inst
  rw [mul_div_assoc] at hl hu hw
  rw [mul_div_assoc,abs_le]
  constructor <;> linarith only [hl,hu,hw]

end WindingBand
#print axioms WindingBand.midpoint_from_deficits
