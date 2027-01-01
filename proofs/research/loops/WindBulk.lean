import WindRate
import WindPins

/-!
# Sufficient infinite-volume and local finite-volume inputs

The physical hypotheses use one-copy spin data only. Bulk half-covariances
are supermultiplicative after normalization and specify their directional
rates. A uniform absolute covariance comparison on a small embedded ball
and ordinary TV mixing under pins suffice for the bond estimates.
-/

open IsingCover IsingCover.Periodic IsingCost IsingTower Filter TopologicalSpace
open scoped Classical Topology
noncomputable section
namespace IsingWind

variable {A B T J H : Type*} [NormedAddCommGroup A] [AddCommGroup B] [MetricSpace T]
  [AddCommGroup H] {Λ : AddSubgroup A} {D : Deck Λ T H}
  {Γ : ℕ → AddSubgroup B} {d : J → B}

/-- F is half the ordinary spin covariance on the infinite lattice. -/
structure Bulk (B : Type*) [AddCommGroup B] where
  F : B → ℝ
  ξ : B → ℝ
  pos : ∀ w, 0 < F w
  super : ∀ x y, F x * F y ≤ F (x+y) * F 0
  rate : ∀ w, Rate (fun k => F (k • w)) (ξ w)

namespace Bulk
variable (C : Bulk B)

theorem multiples (w : B) (k : ℕ) : C.F 0 * (C.F w / C.F 0)^k ≤ C.F (k • w) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ,← mul_assoc,add_smul,one_smul]
    have h₀ := C.pos 0
    refine (mul_le_mul_of_nonneg_right ih (div_nonneg (C.pos _).le h₀.le)).trans ?_
    rw [← mul_div_assoc]
    exact (div_le_iff₀ h₀).mpr (C.super _ _)

/-- The sharp exponential upper estimate follows from the directional
rate and supermultiplicativity. No uniform angular asymptotic is used. -/
theorem upper (w : B) : C.F w ≤ C.F 0 * Real.exp (-C.ξ w) := by
  have hp := C.pos 0
  have hq := C.pos w
  by_contra! h
  let a := -Real.log (C.F w / C.F 0)
  have ha : a < C.ξ w := by
    have ht : Real.exp (-C.ξ w) < C.F w / C.F 0 :=
      (lt_div_iff₀ hp).mpr (by rwa [mul_comm])
    have hl := (Real.exp_lt_exp.mp (ht.trans_eq
      (Real.exp_log (div_pos hq hp)).symm))
    unfold a
    linarith
  obtain ⟨b,hb,hb'⟩ := exists_between ha
  obtain ⟨n,hn,hm⟩ := ((C.rate w).1 b hb' |>.and
    (absorb (C:=2/C.F 0) hb 0)).exists
  have hu := C.multiples w n
  have he : (C.F w/C.F 0)^n = scale a n := by
    rw [scale,show -a = Real.log (C.F w/C.F 0) by simp [a],mul_comm,
      Real.exp_nat_mul,Real.exp_log (by positivity)]
  rw [he] at hu
  rw [pow_zero,mul_one,div_mul_eq_mul_div,div_le_iff₀ hp] at hm
  linarith [scale_pos b n]

end Bulk

variable [∀ n, Fintype (B ⧸ Γ n)] [Fintype J] [∀ n, DecidableEq (B ⧸ Γ n)] [DecidableEq J]

/-- The finite-index quotients implement scaling by n in the bulk norm.
The count V is the volume of a fundamental cell. -/
structure Scaling (M : Mesh D Γ d) (C : Bulk B) (V : ℝ) : Prop where
  volume : 0 < V
  count : ∀ᶠ n in atTop, (Fintype.card (B ⧸ Γ n):ℝ) = V*(n:ℝ)^3
  norm : ∀ᶠ n in atTop, ∀ w, ‖M.ι n w‖ * (n:ℝ) = C.ξ w
  lifts : ∀ᶠ n in atTop, ∀ l : Λ, ∃ t ∈ Γ n, M.ι n t = l
  faithful : ∀ᶠ n in atTop, Faithful (Γ n) (M.ι n) D.m

/-- Absolute one-replica estimates, with no bond-event bounds. -/
structure LocalSpin (M : Mesh D Γ d) (K : J → ℝ) (h : ℝ) (C : Bulk B) : Prop where
  ferro : ∀ i, 0 ≤ K i
  field : 0 ≤ h
  pins : ∀ δ > 0, ∀ᶠ n in atTop, PinMix (Mesh.graphs Γ d K h n) (M.z n) δ
  comparison : ∃ r > 0, ∃ c > 0, ∀ᶠ n in atTop, ∀ w : B, ‖M.ι n w‖ < r →
    |(Mesh.graphs Γ d K h n).covariance 0 (proj (Γ n) w) / 2 - C.F w| ≤ scale c n

variable {M : Mesh D Γ d} {K : J → ℝ} {h : ℝ} {C : Bulk B} {V : ℝ}

omit [∀ n, DecidableEq (B ⧸ Γ n)] [DecidableEq J] [Fintype J] in
theorem Scaling.shrink (hs : Scaling M C V) (w : B) :
    Tendsto (fun n => M.ι n w) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  filter_upwards [hs.norm,tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop
    (C.ξ w / ε)),eventually_gt_atTop (0:ℕ)] with n hn h₁ h₂
  rw [dist_zero_right]
  have hu := (div_lt_iff₀ he).mp (show C.ξ w / ε < (n:ℝ) from h₁)
  exact lt_of_mul_lt_mul_right (by rw [hn,mul_comm ε]; exact hu) (Nat.cast_nonneg n)

omit [DecidableEq J] in
theorem LocalSpin.fixed (hi : LocalSpin M K h C) (hs : Scaling M C V) (w : B) :
    Tendsto (fun n => (Mesh.graphs Γ d K h n).covariance 0 (proj (Γ n) w) / 2)
      atTop (𝓝 (C.F w)) := by
  obtain ⟨r,hr,c,hc,h⟩ := hi.comparison
  apply Metric.tendsto_nhds.mpr
  intro ε he
  filter_upwards [h,(hs.shrink w).norm.eventually (gt_mem_nhds (by simpa using hr : ‖(0:A)‖ < r)),
    (vanishes hc).eventually (gt_mem_nhds he)] with n hn ht hu
  rw [Real.dist_eq]
  exact (hn w ht).trans_lt hu

def LocalSpin.axis (hi : LocalSpin M K h C) (hs : Scaling M C V) (v : B) :
    Axis Γ d K h v (C.ξ v) where
  F k := C.F (k • v)
  localLimit k _ := hi.fixed hs (k • v)
  rate := C.rate v

omit [∀ n, Fintype (B ⧸ Γ n)] [∀ n, DecidableEq (B ⧸ Γ n)] [DecidableEq J] [Fintype J] in
theorem lift_pair (M : Mesh D Γ d) {n : ℕ} {r : ℝ}
    (hl : ∀ l : Λ, ∃ t ∈ Γ n, M.ι n t = l) (x y : B ⧸ Γ n)
    (hd : dist (M.z n x) (M.z n y) < r) :
    ∃ w, y = x + proj (Γ n) w ∧ ‖M.ι n w‖ < r ∧ dist (M.z n x) (M.z n y) ≤ ‖M.ι n w‖ := by
  let u := rep (Γ n) x
  let v := rep (Γ n) y
  have hu : proj (Γ n) u = x := proj_rep _ _
  have hv : proj (Γ n) v = y := proj_rep _ _
  have he : dist (D.Q.π (M.ι n v)) (D.Q.π (M.ι n u)) < r := by
    rwa [← M.cohere,← M.cohere,hu,hv,dist_comm]
  obtain ⟨l,hb⟩ := D.approx _ _ _ he
  obtain ⟨t,ht,hl⟩ := hl l
  refine ⟨v-t-u,?_,?_,?_⟩
  · rw [map_sub,map_sub,hv,hu,(proj_zero _).mpr ht,sub_zero,add_sub_cancel]
  · rwa [map_sub,map_sub,hl]
  have hh := D.Q.short (M.ι n (v-t)) (M.ι n u)
  rw [← M.cohere,← M.cohere,map_sub,hu,hv,(proj_zero _).mpr ht,sub_zero,dist_comm] at hh
  rw [map_sub]
  exact hh

theorem LocalSpin.analytic (hi : LocalSpin M K h C) (hs : Scaling M C V) :
    ∃ a, Analytic (Mesh.graphs Γ d K h) M.z a := by
  obtain ⟨r,hr,c,hc,hcomp⟩ := hi.comparison
  let a := min (r/4) (c/4)
  have h₁ : 2*a < r := by linarith [show a ≤ r/4 from min_le_left _ _]
  have h₂ : 2*a ≤ c := by linarith [show a ≤ c/4 from min_le_right _ _]
  refine ⟨a,by unfold a; positivity,Eventually.of_forall (fun _ e => hi.ferro e.2),?_,?_⟩
  · intro δ hd
    filter_upwards [hi.pins (δ/4) (by positivity),M.tiny K h _ (by positivity : 0 < δ/8)] with n hp ht
    exact ratio (fun e => hi.ferro e.2) hd ht hp
  let B₀ := C.F 0+1
  have hB : 0 < B₀ := add_pos (C.pos _) zero_lt_one
  refine ⟨V^2*B₀+1,6,?_⟩
  filter_upwards [hs.count,hs.norm,hs.lifts,hcomp,eventually_ge_atTop (1:ℕ)]
    with n hn hnorm hl ht hpos
  have hp : (1:ℝ) ≤ n := by exact_mod_cast hpos
  have hpow := one_le_pow₀ (n:=6) hp
  have hplus : 0 ≤ V^2*B₀*(n:ℝ)^6 := by positivity
  refine ⟨B₀,hB.le,by linarith,?_,?_⟩
  · rw [hn]
    linarith
  intro x y _ hdist
  obtain ⟨w,he,hw,hxy⟩ := lift_pair M hl x y (hdist.trans_lt h₁)
  have hu := (abs_le.mp (ht w hw)).2
  have hb := C.upper w
  rw [← hnorm,← neg_mul] at hb
  change C.F w ≤ C.F 0 * scale ‖M.ι n w‖ n at hb
  have h₃ := hb.trans (mul_le_mul_of_nonneg_left (scale_anti hxy n) (C.pos _).le)
  have h₄ := scale_anti (hdist.trans h₂) n
  change (lattice (Γ n) d K h).covariance _ _ / 2 ≤ _
  rw [he,covariance_shift]
  rw [he] at h₃ h₄
  unfold B₀
  linarith

end IsingWind

#print axioms IsingWind.Bulk.multiples
#print axioms IsingWind.Bulk.upper
#print axioms IsingWind.Scaling.shrink
#print axioms IsingWind.LocalSpin.fixed
#print axioms IsingWind.lift_pair
#print axioms IsingWind.LocalSpin.analytic
