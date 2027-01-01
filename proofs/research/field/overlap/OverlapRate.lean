import OverlapLimit

noncomputable section
open Filter Topology Real IsingBand
namespace SpinOverlap

variable {C c b d g w a l V T e : ℝ} {N n : ℕ} {f : ℕ → ℝ}

theorem floor_rate (hN : 8 ≤ N) (hn : 2*N ≤ n) (hg : d < g) :
    rate (g-d) (n/N) ≤ rate ((g-d)/(2*N)) n := by
  have hp : 0 < N := by omega
  have hq := Nat.mod_lt n hp
  have hr := Nat.mod_add_div n N
  have hu : (n:ℝ) ≤ 2 * N * (↑(n/N) : ℝ) := by
    exact_mod_cast (show n ≤ 2*N*(n/N) by rw [mul_assoc]; omega)
  have ht : 0 < 2 * (N:ℝ) := by positivity
  apply exp_le_exp.mpr
  rw [neg_mul, neg_mul, neg_le_neg_iff, div_mul_eq_mul_div, div_le_iff₀ ht]
  exact (mul_le_mul_of_nonneg_left hu (sub_nonneg.mpr hg.le)).trans (le_of_eq (by ring))

def Sees (C c b d g w a V : ℝ) (n : ℕ) (f : ℕ → ℝ) : Prop :=
  Window C c b d g w a n f ∧ a ≤ V ∧ |V - f 0| ≤ C*rate c n

theorem ratio {A : ℝ} (hl : 0 < l) (ha : l ≤ A) (hu : A ≤ T)
    (he : e ≤ l/2) (hV : |V - T| ≤ e) (h₁ : |a-A| ≤ e) :
    l/2 ≤ V ∧ |a/V - A/T| ≤ (4/l)*e := by
  have hv : l / 2 ≤ V := by linarith only [he,ha,hu,(abs_le.mp hV).1]
  have hv' : 0 < V := (half_pos hl).trans_le hv
  have hp := (hl.trans_le ha).trans_le hu
  have he' := (abs_nonneg _).trans h₁
  refine ⟨hv,?_⟩
  have hk : |A/T| ≤ 1 := by
    rw [abs_of_pos (div_pos (hl.trans_le ha) hp)]
    exact (div_le_one hp).mpr hu
  have hq : |a - A - A / T * (V - T)| ≤ e+e :=
    (abs_sub _ _).trans (add_le_add h₁ (by
      rw [abs_mul]
      exact (mul_le_mul hk hV (abs_nonneg _) zero_le_one).trans (by rw [one_mul])))
  rw [show a/V - A/T = (a-A-A/T*(V-T))/V by field_simp; ring,abs_div,abs_of_pos hv']
  apply (div_le_iff₀ hv').mpr
  rw [div_mul_eq_mul_div 4 l e,div_mul_eq_mul_div _ l V,le_div_iff₀ hl]
  nlinarith only [mul_le_mul_of_nonneg_right hq hl.le, mul_le_mul_of_nonneg_left hv he']

variable {X : Type} [TopologicalSpace X] {ω A : X → ℝ} {F : X → ℕ → ℝ}

theorem Amplitude.bulk (H : Amplitude C d g ω F A) {x : X} (t : ℕ) :
    |F x t - A x * rate (ω x) t| ≤ C * rate (g-d+ω x) t := by
  have h := H.error x t
  rw [tilt,div_sub' (rate_pos _ _).ne',abs_div,
      abs_of_pos (rate_pos _ _),div_le_iff₀ (rate_pos _ _),mul_assoc] at h
  rw [mul_comm (rate (ω x) t) (A x)] at h
  simpa only [rate,neg_add,add_mul,exp_add] using h

theorem Amplitude.center (H : Amplitude C d g ω F A)
    (hg : d < g) (x : X) (h : ∀ ε : ℝ, 0 < ε →
      ∀ᶠ t in atTop, rate (ω x + ε) t ≤ F x t) :
    0 < A x := by
  by_contra! hz
  have h₀ := le_antisymm hz (H.bounds x).1
  let ε := (g-d)/2
  have hp : 0 < ε := by unfold ε; linarith
  obtain ⟨t,h₁,h₂⟩ := ((h ε hp).and
    ((decay hp C).eventually (gt_mem_nhds zero_lt_one))).exists
  have he := H.error x t
  rw [h₀,sub_zero] at he
  have h₃ := (div_le_iff₀ (rate_pos (ω x) t)).mp
    ((le_abs_self _).trans he : F x t / rate (ω x) t ≤ _)
  have h₄ : C * rate ε t < 1 := h₂
  have eq : C * rate (g-d) t * rate (ω x) t = C * rate ε t * rate (ω x + ε) t := by
    unfold rate ε
    rw [mul_assoc,mul_assoc,←exp_add,←exp_add]
    ring_nf
  rw [eq] at h₃
  exact (not_lt_of_ge (h₁.trans h₃))
    (mul_lt_of_lt_one_left (rate_pos _ _) h₄)

theorem Amplitude.lower (H : Amplitude C d g ω F A)
    (hg : d < g) (x : X) (h : ∀ ε : ℝ, 0 < ε →
      ∀ᶠ t in atTop, rate (ω x + ε) t ≤ F x t) :
    ∃ l > 0, ∀ᶠ y in 𝓝 x, l ≤ A y := by
  have hp := H.center hg x h
  exact ⟨A x/2,half_pos hp,(H.continuous.continuousAt.eventually
    (lt_mem_nhds (half_lt_self hp))).mono fun _ hh => le_of_lt hh⟩

theorem convergence (R : Rates c b d g) (H : Amplitude C d g ω F A)
    (hC : 0 ≤ C) (hl : 0 < l) :
    ∃ η > 0, ∀ᶠ n in atTop, ∀ x a V, l ≤ A x →
      Sees C c b d g (ω x) a V n (F x) →
      l/2 ≤ a ∧ a ≤ V ∧
      |a - A x| ≤ rate η n ∧
      |a/V - A x/F x 0| ≤ (4/l)*rate η n := by
  obtain ⟨N,h8,hN⟩ := scaling R.locality d
  have hnz : 0 < N := by omega
  let δ := min (min (c/2) (b-d)) ((g-d)/(2*N))
  have hδ : 0 < δ := lt_min (lt_min (half_pos R.locality) (sub_pos.mpr R.upper))
    (div_pos (sub_pos.mpr R.gap) (by positivity))
  have hδc : δ ≤ c := le_trans (min_le_of_left_le (min_le_left _ _)) (half_le_self R.locality.le)
  refine ⟨δ/2,half_pos hδ,?_⟩
  filter_upwards [eventually_ge_atTop (2*N),small R.upper,
    IsingTower.absorb (C:=7*C) (half_lt_self hδ) 0,
    (vanish (half_pos hδ)).eventually (gt_mem_nhds (half_pos hl))]
    with n hn hs hsp hv
  intro x a V ha h
  have hₙ : 0 < n := by omega
  rw [pow_zero,mul_one] at hsp
  change 7*C*rate δ n ≤ rate (δ/2) n at hsp
  have he : |a - A x| ≤ rate (δ/2) n := by
    have h₁ := h.1.approx R.locality hN h8 hₙ hs (Nat.mul_div_le n N)
    have h₂ := H.error x (n/N)
    have h₃ := mul_le_mul_of_nonneg_left
      ((floor_rate h8 hn R.gap).trans (rate_anti (min_le_right (min (c/2) (b-d)) _) _)) hC
    have h₄ := mul_le_mul_of_nonneg_left
      (rate_anti (min_le_left _ _) n : rate (min (c/2) (b-d)) n ≤ rate δ n)
      (by positivity : 0 ≤ 5*C)
    refine (abs_sub_le _ (tilt (ω x) (F x) (n/N)) _).trans ?_
    rw [abs_sub_comm a]
    exact (add_le_add h₁ h₂).trans (by unfold δ at *; linarith only [h₃,h₄,hsp])
  have hV : |V-F x 0| ≤ rate (δ/2) n := by
    refine h.2.2.trans ((mul_le_mul_of_nonneg_left (rate_anti hδc n) hC).trans ?_)
    exact (mul_le_mul_of_nonneg_right (by linarith : C ≤ 7*C) (rate_pos _ _).le).trans hsp
  have hv' : rate (δ/2) n ≤ l/2 := le_of_lt hv
  exact ⟨by linarith only [ha,hv',(abs_le.mp he).1],h.2.1,he,
    (ratio hl ha (H.bounds x).2.2 hv' hV he).2⟩

end SpinOverlap
#print axioms SpinOverlap.Amplitude.bulk
#print axioms SpinOverlap.Amplitude.lower
#print axioms SpinOverlap.convergence
