import SpinHilbert
open Finset IsingBand
noncomputable section
namespace Spin

/-! # Trace of the centered spin transfer in a complete character basis -/

theorem mode_trace {n : ℕ} [NeZero n] {S : Spectrum n}
    {A : Space (Mom n) →ₗ[ℂ] Space (Mom n)} {D : Decomposition S A}
    (hd : Complete D) (t : ℕ) : LinearMap.trace ℂ _ (A^t) = (S.trace t : ℂ) := by
  classical
  let v : S.modes → Space (Mom n) := fun i => D.vec i
  have li : LinearIndependent ℂ v := by
    apply Fintype.linearIndependent_iff.mpr
    intro g hg j
    let f := fun i => if h : i ∈ S.modes then g ⟨i,h⟩ else 0
    have he : ∑ i ∈ S.modes, f i • D.vec i = 0 := by
      rw [← sum_attach]
      simpa [f,v] using hg
    simpa [f] using hd.1 f he _ j.2
  have sp : ⊤ ≤ Submodule.span ℂ (Set.range v) := by
    intro x _
    obtain ⟨c,hc⟩ := hd.2 x
    rw [← sum_attach] at hc
    exact (Submodule.mem_span_range_iff_exists_fun ℂ).mpr ⟨fun i => c i,hc.symm⟩
  let b := Module.Basis.mk li sp
  have hv (i : S.modes) : (A^t) (b i) = (S.val i : ℂ)^t • b i := by
    have h : A (b i) = (S.val i : ℂ) • b i := by
      rw [Complex.coe_smul,show b i = v i from Module.Basis.mk_apply li sp i]
      exact D.eig i i.2
    induction t with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', Module.End.mul_apply, ih, map_smul, h, smul_smul, pow_succ]
  rw [LinearMap.trace_eq_matrix_trace ℂ b, Matrix.trace, Spectrum.trace,
    ← sum_attach S.modes,Complex.ofReal_sum]
  refine sum_congr rfl fun i _ => ?_
  simp [Matrix.diag_apply, LinearMap.toMatrix_apply, hv]

variable {T : Type} [Fintype T] [DecidableEq T]

def insertC : (Finset T → ℂ) →ₗ[ℂ] Space T where
  toFun f := ∑ x, f x • pack (Pi.single x 1)
  map_add' f g := by simp only [Pi.add_apply, add_smul, sum_add_distrib]
  map_smul' c f := by simp only [Pi.smul_apply, smul_eq_mul, smul_sum, mul_smul, RingHom.id_apply]

def anchoredC : Space T →ₗ[ℂ] (Finset T → ℂ) where
  toFun x X := ∑ i, x i * ((cost i.val)⁻¹ * hit i.val X : ℝ)
  map_add' f g := by funext X; simp [add_mul,sum_add_distrib]
  map_smul' c f := by funext X; simp [mul_assoc,mul_sum]

theorem insert_pack (f : Fn T) : insertC (fun X => (f X : ℂ)) = pack f := by
  have he : ∑ X, f X • Pi.single X (1:ℝ) = f := by
    funext Y
    simp [Finset.sum_apply, Pi.single_apply]
  have hh := congrArg pack he
  rw [map_sum] at hh
  simp_rw [map_smul, ← Complex.coe_smul] at hh
  exact hh

theorem anchor_pack (f : Fn T) (X) : anchoredC (pack f) X = ((f X - f ∅ : ℝ) : ℂ) := by
  let F (A : Finset T) := coef f A * (hit A X - hit A ∅)
  have hx (U : Finset T) : f U = ∑ A, coef f A * hit A U := by
    have ht := congrFun (synthesize f) U
    rw [Finset.sum_apply] at ht
    exact ht.symm
  have he : f X - f ∅ = ∑ A : Idx T, F A.1 := by
    rw [hx X, hx ∅, ← sum_sub_distrib, ← sum_subtype (p := fun A : Finset T => A ≠ ∅)
      (univ.erase ∅) (by simp) F]
    rw [← sum_erase_add _ _ (mem_univ (∅ : Finset T))]
    simp only [F, mul_sub]
    have h : hit (∅ : Finset T) X = hit (∅ : Finset T) ∅ := by simp [hit]
    rw [h, sub_self, add_zero]
  rw [he, Complex.ofReal_sum]
  refine sum_congr rfl fun i _ => ?_
  have hz : hit i.val ∅ = 0 := by simp [hit,i.property]
  unfold F
  rw [pack_apply, hz, sub_zero, ← Complex.ofReal_mul]
  have hc := cost_pos i.val
  congr 1
  field_simp

variable {W : Finset T → Finset T → ℝ} {w μ : Fn T}

theorem retractC (H : StationaryForm W w μ) (x : Space T) :
    insertC (anchoredC x) = x := by
  have hp (f : Fn T) : insertC (anchoredC (pack f)) = pack f := by
    have hh : anchoredC (pack f) = fun X => (((f - K (f ∅) : Fn T) X : ℝ) : ℂ) := funext (anchor_pack f)
    rw [hh, insert_pack,map_sub,pack_K,sub_zero]
  obtain ⟨f,g,_,_,rfl⟩ := split_exists H x
  simp only [pairC,joinC,map_add,map_smul,hp]

theorem packed_power (H : StationaryForm W w μ) (f : Fn T) (t : ℕ) :
    (transition W w ^ t) (pack f) = pack ((expect W w ^ t) f) := by
  induction t with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', pow_succ' (expect W w), Module.End.mul_apply, Module.End.mul_apply,
      ih, expect_pack H.prob]

theorem markov_trace (H : StationaryForm W w μ) (t : ℕ) :
    LinearMap.trace ℂ _ (transition W w ^ t) =
      ((∑ X, (expect W w ^ t) (Pi.single X 1) X : ℝ) : ℂ) - 1 := by
  let A := transition W w ^ t
  have hre : A = (A.comp insertC).comp anchoredC := by
    ext x : 1
    simp [retractC H]
  have hc : ∑ X, (expect W w ^ t) (Pi.single X 1) ∅ = 1 := by
    have hs : ∑ X, Pi.single X (1:ℝ) = K (T := T) 1 := by
      funext Y
      simp [Finset.sum_apply, Pi.single_apply,K]
    have hm : (expect W w ^ t) (K 1) = K 1 := by
      clear hre A
      induction t with
      | zero => simp
      | succ k ih =>
        rw [pow_succ', Module.End.mul_apply, ih]
        funext X
        change (∑ y, kernel W w X y * 1) = 1
        simp [H.prob]
    have hh := congrFun (congrArg (expect W w ^ t) hs) ∅
    rw [map_sum,Finset.sum_apply,hm] at hh
    exact hh
  change LinearMap.trace ℂ _ A = _
  rw [hre, LinearMap.trace_comp_comm', LinearMap.trace_eq_matrix_trace ℂ
    (Pi.basisFun ℂ (Finset T)), Matrix.trace]
  have h1 : (1:ℂ) = ((∑ X, (expect W w ^ t) (Pi.single X 1) ∅ : ℝ) : ℂ) := by rw [hc]; simp
  rw [h1, ← Complex.ofReal_sub, ← sum_sub_distrib, Complex.ofReal_sum]
  refine sum_congr rfl fun X _ => ?_
  have h2 : (Pi.single X (1:ℂ) : Finset T → ℂ) = fun Y => (((Pi.single X (1:ℝ) : Fn T) Y : ℝ) : ℂ) := by
    funext Y; by_cases hh : Y = X <;> simp [hh]
  rw [Matrix.diag_apply,LinearMap.toMatrix_apply,Pi.basisFun_repr,Pi.basisFun_apply,
    h2,LinearMap.comp_apply,LinearMap.comp_apply,insert_pack]
  unfold A
  rw [packed_power H, anchor_pack]

/-- Sum over successive layer configurations with prescribed ends.
At time zero the endpoints must coincide. -/
def strip (W : Finset T → Finset T → ℝ) : ℕ → Finset T → Finset T → ℝ
  | 0, X, Y => if X = Y then 1 else 0
  | t+1, X, Y => ∑ Z, W X Z * strip W t Z Y

def periodicZ (W : Finset T → Finset T → ℝ) (t : ℕ) := ∑ X, strip W t X X

theorem strip_weight {lam : ℝ} (hw : ∀ X, 0 < w X)
    (he : ∀ X, evolve W w X = lam * w X) (hl : 0 < lam) (t : ℕ) (X Y) :
    strip W t X Y * w Y =
      lam^t * w X * (expect W w ^ t) (Pi.single Y 1) X := by
  induction t generalizing X with
  | zero =>
    by_cases h : X = Y <;> simp [strip,h]
  | succ k ih =>
    rw [strip, pow_succ' (expect W w), Module.End.mul_apply]
    change _ = _ * ∑ Z, kernel W w X Z * (expect W w ^ k) (Pi.single Y 1) Z
    rw [sum_mul, mul_sum]
    refine sum_congr rfl fun Z _ => ?_
    rw [mul_assoc,ih,kernel,he,pow_succ]
    have hx := hw X
    field_simp

theorem periodic_trace {n : ℕ} [NeZero n] {S : Spectrum n}
    {U : Finset (Mom n) → Finset (Mom n) → ℝ} {v m : Fn (Mom n)} {lam : ℝ}
    (H : StationaryForm U v m) (hv : ∀ X, 0 < v X)
    (he : ∀ X, evolve U v X = lam * v X) (hl : 0 < lam)
    {D : Decomposition S (transition U v)} (hd : Complete D) (t : ℕ) :
    periodicZ U t = lam^t * (1 + S.trace t) := by
  have h := (markov_trace H t).symm.trans (mode_trace hd t)
  have ha := congrArg Complex.re h
  simp only [Complex.sub_re,Complex.ofReal_re,Complex.one_re] at ha
  rw [← ha,add_sub_cancel, periodicZ,mul_sum]
  refine sum_congr rfl fun X _ => ?_
  apply mul_right_cancel₀ (hv X).ne'
  rw [strip_weight hv he hl]
  ring

variable {n : ℕ} [NeZero n] {κ h p : ℝ}

/-- The physical gauge cancels around the cycle. This theorem combines
the finite model, the Hilbert realization, the full multiplicity result,
the band separation and the periodic partition sum. -/
theorem physical_trace (hn : 3 ≤ n) (hr : Regime p (bond κ) (activity κ h)) :
    ∃ (v : Fn (Mom n)) (lam : ℝ) (S : Spectrum n)
      (V : Decomposition S (IsingTransition n κ h v)),
      (∀ x, 0 < v x) ∧ 0 < lam ∧
      (∀ x, evolve (step (square n) κ h) v x = lam*v x) ∧ Complete V ∧
      Separated S (lead p (bond κ) (activity κ h)) (err p (bond κ) (activity κ h)) ∧
      ∀ t, periodicZ (step (square n) κ h) t = lam^t * (1 + S.trace t) := by
  obtain ⟨v,lam,S,V,hv,hl,he,hc,hb⟩ := physical_band hn hr
  obtain ⟨μ,H⟩ := ising_form hn hr hv he
  exact ⟨v,lam,S,V,hv,hl,he,hc,hb,periodic_trace H hv he hl hc⟩

def cubePressure (n : ℕ) [NeZero n] (κ h : ℝ) :=
  Real.log (periodicZ (step (square n) κ h) n) / (n : ℝ)^3

def cylinderPressure (n : ℕ) (lam : ℝ) := Real.log lam / (n : ℝ)^2

theorem pressure_trace (hn : 3 ≤ n) (hr : Regime p (bond κ) (activity κ h))
    {v : Fn (Mom n)} {lam : ℝ} (hv : ∀ x, 0 < v x) (hl : 0 < lam)
    (he : ∀ x, evolve (step (square n) κ h) v x = lam*v x)
    {S : Spectrum n} {V : Decomposition S (IsingTransition n κ h v)} (hc : Complete V) :
    (n : ℝ)^3 * (cubePressure n κ h - cylinderPressure n lam) = Real.log (1 + S.trace n) := by
  obtain ⟨μ,H⟩ := ising_form hn hr hv he
  have hz : 0 < 1 + S.trace n := by linarith [S.trace_nonneg n]
  have hh : 0 < (n : ℝ) := by positivity
  rw [cubePressure,cylinderPressure,periodic_trace H hv he hl hc,Real.log_mul
    (pow_pos hl _).ne' hz.ne', Real.log_pow]
  field_simp
  ring

open Filter Asymptotics

/-- The physical statements hold from size three onwards. Smaller
indices are irrelevant to all eventual bounds. -/
def PhysicalData (κ h : ℝ) (k : ℕ) (S : Spectrum k) (cube cyl : ℝ) : Prop :=
  ∀ [NeZero k], 3 ≤ k →
    ∃ (v : Fn (Mom k)) (lam : ℝ) (V : Decomposition S (IsingTransition k κ h v)),
      (∀ x, 0 < v x) ∧ 0 < lam ∧
      (∀ x, evolve (step (square k) κ h) v x = lam*v x) ∧ Complete V ∧
      cube = cubePressure k κ h ∧ cyl = cylinderPressure k lam

theorem physical_family (hr : Regime p (bond κ) (activity κ h)) :
    ∃ (S : ∀ k, Spectrum k) (cube cyl : ℕ → ℝ),
      ∀ k, PhysicalData κ h k (S k) (cube k) (cyl k) := by
  suffices he : ∀ k, ∃ (S : Spectrum k) (a b : ℝ), PhysicalData κ h k S a b by
    choose S a b hd using he
    exact ⟨S,a,b,hd⟩
  intro k
  by_cases hk : 3 ≤ k
  · let _ : NeZero k := ⟨by omega⟩
    obtain ⟨v,lam,S,V,hv,hl,he,hc,_⟩ := physical_band hk hr
    exact ⟨S,cubePressure k κ h,cylinderPressure k lam,fun _ => ⟨v,lam,V,hv,hl,he,hc,rfl,rfl⟩⟩
  · let S : Spectrum k :=
      ⟨Mom k,univ,id,fun _ => 0, fun _ _ => le_rfl, id,
        fun _ => mem_univ _, fun _ => rfl,fun _ _ => le_rfl⟩
    exact ⟨S,0,0,fun h3 => (hk h3).elim⟩

/-- After finite closure, only the asymptotic estimates remain. -/
theorem physical_estimator (hr : Regime p (bond κ) (activity κ h))
    {S : ∀ n, Spectrum n} {j : ℕ → ℕ} {m A δ C bulk : ℝ} {cube cyl : ℕ → ℝ}
    (hD : ∀ k, PhysicalData κ h k (S k) (cube k) (cyl k))
    (hm : 0 < m) (hA : 0 < A) (hd : 0 < δ) (hc : 0 ≤ C)
    (hj : ∀ᶠ k : ℕ in atTop, (j k : ℝ) ≤ A * Real.log k)
    (hs : ∀ᶠ k in atTop, (S k).trace (j k) ≤ 1)
    (hgap : ∀ d : ℝ, 0 < d → ∀ᶠ k in atTop, (S k).Gap (m-d))
    (hthird : ∀ᶠ k : ℕ in atTop, |(k : ℝ)^3 * (cube k - bulk) - 3 * (S k).winding| ≤
      C * rate (m+δ) k) :
    ∃ Δ : ℝ, 0 < Δ ∧ ((fun k => estimate (S k) (cyl k) - bulk) =O[atTop]
      (fun k => rate (m+Δ) k / (k : ℝ)^3)) := by
  refine pressure_from_ising hr hm hA hd hc ?_ hj hs hgap ?_ hthird
  · intro k _ hk
    obtain ⟨v,lam,V,hv,_,he,_⟩ := hD k hk
    exact ⟨v,lam,hv,he,⟨V⟩⟩
  · filter_upwards [eventually_ge_atTop 3] with k hk
    let _ : NeZero k := ⟨by omega⟩
    obtain ⟨v,lam,V,hv,hl,he,hc,ha,hb⟩ := hD k hk
    rw [ha,hb]
    exact pressure_trace hk hr hv hl he hc

end Spin

#print axioms Spin.mode_trace
#print axioms Spin.insert_pack
#print axioms Spin.anchor_pack
#print axioms Spin.retractC
#print axioms Spin.packed_power
#print axioms Spin.markov_trace
#print axioms Spin.strip_weight
#print axioms Spin.periodic_trace
#print axioms Spin.physical_trace
#print axioms Spin.pressure_trace
#print axioms Spin.physical_family
#print axioms Spin.physical_estimator
