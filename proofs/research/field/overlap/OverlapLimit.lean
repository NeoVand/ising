import OverlapWindow
import Mathlib.Topology.UniformSpace.UniformApproximation

/-! Compactness extracts a bulk spin residue from approximating finite
sections, without assuming a limiting overlap or a pole of a spin transform. -/
noncomputable section
open Filter Topology Real IsingBand
namespace SpinOverlap
variable {C c b d g w A : ℝ} {n : ℕ} {f : ℕ → ℝ}

theorem Window.zero (H : Window C c b d g w A n f) :
    A ≤ f 0 + C*rate c n := by
  obtain ⟨_,_,_,_,_,_,hl,ha,_⟩ := H
  linarith only [(abs_le.mp (hl 0 (by simp))).1,ha]

structure Rates (c b d g : ℝ) : Prop where
  locality : 0 < c
  upper : d < b
  gap : d < g

theorem scaling (hc : 0 < c) (d : ℝ) : ∃ N : ℕ, 8 ≤ N ∧ 2*d ≤ c*N := by
  obtain ⟨n,hn⟩ := exists_nat_gt (2*d/c)
  refine ⟨max 8 n,le_max_left _ _,?_⟩
  have h : (n:ℝ) ≤ ↑(max 8 n) := by exact_mod_cast le_max_right 8 n
  rw [mul_comm c,← div_le_iff₀ hc]
  exact hn.le.trans h

theorem small (h : d < b) : ∀ᶠ n : ℕ in atTop, 2 * rate (b-d) n ≤ 1 := by
  have h' := (vanish (sub_pos.mpr h)).const_mul (2:ℝ)
  rw [mul_zero] at h'
  exact (h'.eventually (gt_mem_nhds zero_lt_one)).mono fun _ h₁ => le_of_lt h₁

theorem decay {a : ℝ} (ha : 0 < a) (C : ℝ) :
    Tendsto (fun n => C * rate a n) atTop (𝓝 0) := by
  simpa only [mul_zero] using (vanish ha).const_mul C

variable {X : Type} [TopologicalSpace X] {ω : X → ℝ} {F : X → ℕ → ℝ}

structure Amplitude (C d g : ℝ) (ω : X → ℝ) (F : X → ℕ → ℝ) (A : X → ℝ) : Prop where
  bounds : ∀ x, 0 ≤ A x ∧ A x ≤ C ∧ A x ≤ F x 0
  error : ∀ x t, |tilt (ω x) (F x) t - A x| ≤ C * rate (g-d) t
  continuous : Continuous A

def Approximates (C c b d g : ℝ) (ω : X → ℝ) (F : X → ℕ → ℝ) (x : X) : Prop :=
  ∃ z : ℕ → X, Tendsto z atTop (𝓝 x) ∧
    ∃ a : ℕ → ℝ, ∀ᶠ n in atTop, Window C c b d g (ω (z n)) (a n) n (F (z n))

theorem tilt_continuous (hw : Continuous ω) (hf : ∀ t, Continuous (fun x => F x t))
    (t : ℕ) : Continuous (fun x => tilt (ω x) (F x) t) :=
  (hf t).div ((hw.neg.mul continuous_const).rexp) (fun _ => (exp_pos _).ne')

theorem extract (R : Rates c b d g)
    (hw : Continuous ω) (hf : ∀ t, Continuous (fun x => F x t))
    (x : X) (H : Approximates C c b d g ω F x) :
    ∃ a, (0 ≤ a ∧ a ≤ C ∧ a ≤ F x 0) ∧
      ∀ t, |tilt (ω x) (F x) t - a| ≤ C * rate (g-d) t := by
  obtain ⟨z,hz,A,hA⟩ := H
  have hu : ∀ᶠ n in atTop, A n ∈ Set.Icc 0 C := hA.mono fun _ h => ⟨h.lower,h.upper⟩
  obtain ⟨a,⟨ha,ha'⟩,φ,hφ,hlim⟩ := isCompact_Icc.tendsto_subseq' hu.frequently
  have hp := hφ.tendsto_atTop
  have hzz := hz.comp hp
  have hle : a ≤ F x 0 + 0 := by
    refine le_of_tendsto_of_tendsto hlim
      (((hf 0).continuousAt.tendsto.comp hzz).add ((decay R.locality C).comp hp)) ?_
    exact (hp.eventually hA).mono fun _ h => h.zero
  rw [add_zero] at hle
  refine ⟨a,⟨ha,ha',hle⟩,?_⟩
  intro t
  obtain ⟨N,h8,hN⟩ := scaling R.locality d
  have he := decay (lt_min (half_pos R.locality) (sub_pos.mpr R.upper)) (5*C)
  have ht := (tilt_continuous hw hf t).continuousAt.tendsto.comp hzz
  rw [←zero_add (C*rate (g-d) t)]
  refine le_of_tendsto_of_tendsto ((ht.sub hlim).abs) ((he.comp hp).add_const _) ?_
  filter_upwards [hp.eventually hA,hp.eventually (small R.upper),
    hp.eventually (eventually_gt_atTop 0),hp.eventually (eventually_ge_atTop (N*t))]
    with n h hn h₁ h₂
  exact h.approx R.locality hN h8 h₁ hn h₂

theorem amplitude_exists (R : Rates c b d g) (hw : Continuous ω)
    (hf : ∀ t, Continuous (fun x => F x t))
    (H : ∀ x, Approximates C c b d g ω F x) :
    ∃ A, Amplitude C d g ω F A := by
  choose a ha he using fun x => extract R hw hf x (H x)
  have ht : TendstoUniformly (fun t x => tilt (ω x) (F x) t) a atTop := by
    apply Metric.tendstoUniformly_iff.2
    intro ε hε
    filter_upwards [(decay (sub_pos.mpr R.gap) C).eventually (gt_mem_nhds hε)] with t ht
    intro x
    rw [dist_comm,Real.dist_eq]
    exact lt_of_le_of_lt (he x t) ht
  exact ⟨a,ha,he,ht.continuous (Eventually.of_forall (tilt_continuous hw hf)).frequently⟩

end SpinOverlap
#print axioms SpinOverlap.extract
#print axioms SpinOverlap.amplitude_exists
