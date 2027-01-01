import PoleOrigin
import CyclicHeight
import OverlapBridge
import OverlapStationary
import OverlapBulk

/-! A single normalized renewal law, a common sampled dispersion and
real-space spin data. The local root and the physical spin weights are
on the same branch. The only complex spin input is the extension of
the dispersion. -/
noncomputable section
open Filter Topology Real Finset Metric IsingBand WindingBand IsingCyclic SpinOverlap
open scoped Classical
namespace SpinSynthesis

variable {X : Type} [TopologicalSpace X] {G : X → ℂ → ℂ} {χ : X → Offset → ℂ}
  {x : X} {Ω : X → ℝ} {p : Pole.Law}

omit [TopologicalSpace X] in
theorem sublaw (H : Pole.LawSeries p G χ x) : SubLaw p := by
  intro t
  have h := H.probability.summable
  rw [←H.probability.tsum_eq,h.tsum_prod]
  refine le_trans ?_ (h.prod.sum_le_tsum (range (t+1))
    (fun _ _ => tsum_nonneg (fun _ => H.law.nonneg _ _)))
  exact sum_le_sum fun j _ => (h.prod_factor j).sum_le_tsum _ (fun _ _ => H.law.nonneg _ _)

omit [TopologicalSpace X] in
theorem normalized (H : Pole.LawSeries p G χ x) (y : X) : G y 0 = 1 := by
  have hs := H.series y 0 (by simp)
  have he : (fun v => (Pole.massAt p v : ℂ) * Pole.phase (χ y) 0 v) = fun _ => 0 := by
    funext v
    rcases v with ⟨j,u⟩
    cases j <;> simp [Pole.massAt,Pole.phase,H.law.no_zero]
  rw [he] at hs
  exact (sub_eq_zero.mp (hs.unique hasSum_zero)).symm

open scoped NNReal ENNReal

omit [TopologicalSpace X] in
theorem grid_series (H : Pole.LawSeries p G χ x) {n : ℕ} [NeZero n] {q : Mom n} {y : X}
    (he : ∀ u, χ y u = physicalGrid n q (residue n u)) {z : ℂ} (hz : z ∈ closedBall 0 1) :
    HasSum (fun j => Pole.eval q (p j) * z^j) (1-G y z) := by
  apply (H.series y z hz).prod_fiberwise
  intro j
  let B := (p j).coeff.support
  have hs (u : Offset) (hu : u ∉ B) : (p j).coeff u = 0 := Finsupp.notMem_support_iff.mp hu
  rw [Pole.eval_eq q (p j) B hs,WindingBand.transform,sum_mul]
  convert hasSum_sum_of_ne_finset_zero (s:=B)
    (f:=fun u => (Pole.massAt p (j,u):ℂ)*Pole.phase (χ y) z (j,u))
    (fun u hu => by simp [Pole.massAt,hs u hu]) using 1
  refine sum_congr rfl fun u _ => ?_
  simp only [Pole.massAt,Pole.phase,he]
  ring
  infer_instance

omit [TopologicalSpace X] in
theorem grid_jet (H : Pole.LawSeries p G χ x) {n : ℕ} [NeZero n] {q : Mom n} {y : X}
    (he : ∀ u, χ y u = physicalGrid n q (residue n u)) (j : ℕ) :
    Pole.eval q (p j) = Pole.jet (1-G y) j := by
  let a := fun j => Pole.eval q (p j)
  let P := FormalMultilinearSeries.ofScalars ℂ a
  have hs : Summable a := by
    simpa only [one_pow,mul_one] using
      (grid_series H he (z:=1) (by simp)).summable
  have hb : HasFPowerSeriesOnBall (1-G y) P 0 (↑(1:ℝ≥0) : ℝ≥0∞) := by
    refine ⟨P.le_radius_of_summable (r:=1) ?_,by norm_num,?_⟩
    · simpa only [P,FormalMultilinearSeries.ofScalars_norm,NNReal.coe_one,one_pow,mul_one]
        using hs.norm
    · intro z hz
      rw [Metric.eball_coe,NNReal.coe_one] at hz
      simp only [P,FormalMultilinearSeries.ofScalars_apply_eq,smul_eq_mul,zero_add]
      exact grid_series H he (ball_subset_closedBall hz)
  have hat := hb.hasFPowerSeriesAt
  have h := hat.eq_formalMultilinearSeries hat.analyticAt.hasFPowerSeriesAt
  exact congrFun (FormalMultilinearSeries.ofScalars_series_injective ℂ ℂ h) j

variable {R a K L c m : ℝ} {W : Plane → ℂ} {C : ℕ → Offset → ℝ}

/-- Real momenta in a complex two-dimensional ball. -/
abbrev Patch (R : ℝ) := {z : Plane // Flat z ∧ z ∈ ball 0 R}

def center (hR : 0 < R) : Patch R := ⟨0,⟨rfl,rfl⟩,mem_ball_self hR⟩
def spinF (C : ℕ → Offset → ℝ) (y : Patch R) (t : ℕ) := Bulk.fourier C t y.val

theorem transform_bound (H : Bulk.Decay a K C) (hR : R ≤ a) (y : Patch R) (t : ℕ) :
    |spinF C y t| ≤ ∑' u, Bulk.envelope a K u := by
  have hb := H.bound t (ball_subset_ball hR y.property.2)
  rwa [Bulk.real_value C _ y.property.1,Complex.norm_real,Real.norm_eq_abs] at hb

theorem tube (H : Bulk.Decay a K C) (hR : 0 < R) (hR' : R ≤ a)
    {ω : Patch R → ℝ} (hd : DifferentiableOn ℂ W (ball 0 R))
    (he : ∀ y : Patch R, W y.val = ω y) :
    Tube (fun y : Patch R => y.val) ω (spinF C) 0 := by
  have ht := (hd.continuousOn.continuousAt (ball_mem_nhds _ hR)).norm
  obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp
    (ht.eventually (gt_mem_nhds (lt_add_one ‖W 0‖)))
  let T := ∑' u, Bulk.envelope a K u
  have hT : 0 ≤ T := (abs_nonneg _).trans (transform_bound H hR' (center hR) 0)
  have hb : ball (0:Plane) (min R r) ⊆ ball 0 R := ball_subset_ball (min_le_left _ _)
  have hb' := hb.trans (ball_subset_ball hR')
  refine ⟨⟨rfl,rfl⟩,min R r,lt_min hR hr,‖W 0‖+1,by positivity,T,hT,W,
    Bulk.transform C,fun w hw hf => ⟨⟨w,hf,hb hw⟩,rfl⟩,hd.mono hb,
    fun t => (H.extension t).mono hb',?_,?_⟩
  · intro w hw
    have h : ‖W w‖ < ‖W 0‖ + 1 := hs (ball_subset_ball (min_le_right _ _) hw)
    exact ⟨(Complex.re_le_norm _).trans h.le,fun t => H.bound t (hb' hw)⟩
  · exact fun y _ => ⟨he y,fun t => Bulk.real_value C t y.property.1⟩

variable {κ h b d g : ℝ} {D : ∀ n, Dispersion n} {ω : Patch R → ℝ}

theorem locality (H : Bulk.Decay a K C) (hR : R ≤ a) (hc : 0 < c)
    {P : Mesh D d ω}
    (hl : ∀ᶠ n in atTop, ∀ [NeZero n] {lam : ℝ} {S : Spectrum n}
      (Z : Frame κ h lam S) q y, P.samples n q y →
      ∀ t, 8*t ≤ n → |spinF C y t - Z.covariance q t| ≤ L * rate c n) :
    Locality P κ h ((∑' u, Bulk.envelope a K u) + |L|) c (spinF C) := by
  filter_upwards [hl] with n hn
  intro _ lam S Z q y hy
  have h₀ := transform_bound H hR y 0
  refine ⟨fun t ht => (hn Z q y hy t ht).trans (mul_le_mul_of_nonneg_right
    (by linarith only [h₀,abs_nonneg (spinF C y 0),le_abs_self L]) (rate_pos _ _).le),?_⟩
  have hv := hn Z q y hy 0 (by simp)
  have hm := mul_le_mul (le_abs_self L) (rate_le hc.le n) (rate_pos _ _).le (abs_nonneg _)
  linarith only [(abs_le.mp h₀).2,(abs_le.mp hv).1,hm]


theorem fraction (H : Bulk.Decay a K C) (hR : 0 < R) {A : Patch R → ℝ}
    (ha : Holomorphic (fun y : Patch R => y.val) A 0)
    (hp : 0 < spinF C (center hR) 0) :
    Holomorphic (fun y : Patch R => y.val) (fun y => A y / spinF C y 0) 0 := by
  obtain ⟨r,hr,f,hd,hf⟩ := ha
  have hpos : Bulk.transform C 0 0 ≠ 0 := by
    rw [Bulk.real_value C _ (show Flat 0 from ⟨rfl,rfl⟩)]
    exact_mod_cast (show Bulk.fourier C 0 0 ≠ 0 from hp.ne')
  have hc := (H.extension 0).continuousOn.continuousAt (ball_mem_nhds _ H.rate)
  obtain ⟨s,hs,hsub⟩ := Metric.mem_nhds_iff.mp (hc.eventually_ne hpos)
  let ρ := min r (min a s)
  have hr' : ball (0:Plane) ρ ⊆ ball 0 r := ball_subset_ball (min_le_left _ _)
  have ha' : ball (0:Plane) ρ ⊆ ball 0 a :=
    ball_subset_ball (min_le_of_right_le (min_le_left _ _))
  have ht : ball (0:Plane) ρ ⊆ ball 0 s :=
    ball_subset_ball (min_le_of_right_le (min_le_right _ _))
  refine ⟨ρ,lt_min hr (lt_min H.rate hs),_,
    (hd.mono hr').mul (((H.extension 0).mono ha').inv (fun _ hu => hsub (ht hu))),?_⟩
  intro y hy
  change f y.val * (Bulk.transform C 0 y.val)⁻¹ = _
  rw [hf y (hr' hy),Bulk.real_value C _ y.property.1,Complex.ofReal_div,div_eq_mul_inv]
  rfl

/-- The actual labels of the finite characters in the common frequency
space. The very same map is used to sample the spin covariance. -/
def Labels (χ : X → Offset → ℂ) (Ω : X → ℝ) (x : X)
    (I J : Set X) (D : ∀ n, Dispersion n) (Y : ∀ n, Mom n → X) : Prop :=
  ∀ᶠ n in atTop, ∀ [NeZero n],
    (0:Mom n) ∈ (D n).Q ∧ Y n 0 = x ∧
    (∀ q ∈ (D n).Q, Y n q ∈ I ∧ (D n).ω q = Ω (Y n q)) ∧
    (∀ q, q ∉ (D n).Q → Y n q ∈ J) ∧
    (∀ q u, χ (Y n q) u = physicalGrid n q (residue n u))

def Here (D : ∀ n, Dispersion n) (Y : ∀ n, Mom n → X) (σ : Patch R → X)
    (n : ℕ) (q : Mom n) (z : Patch R) := q ∈ (D n).Q ∧ Y n q = σ z

variable {I J : Set X} {Y : ∀ n, Mom n → X} {σ : Patch R → X}

omit [TopologicalSpace X] in
theorem Labels.mesh (H : Labels χ Ω x I J D Y) (hω : ∀ z, Ω (σ z) ≤ d)
    (hd : ∀ y, ∃ z : ℕ → Patch R, Tendsto z atTop (𝓝 y) ∧
      ∀ᶠ n in atTop, ∃ q, Here D Y σ n q (z n)) :
    ∃ P : Mesh D d (Ω ∘ σ), ∀ᶠ n in atTop, ∀ q z, P.samples n q z ↔ Here D Y σ n q z := by
  let E := fun n q z => Here D Y σ n q z ∧ (D n).ω q = Ω (σ z)
  have he : ∀ᶠ n in atTop, ∀ q z, E n q z ↔ Here D Y σ n q z := by
    filter_upwards [H,eventually_gt_atTop 0] with n hn hpos
    let _ : NeZero n := ⟨hpos.ne'⟩
    exact fun q z => ⟨And.left,fun h =>
      ⟨h,((hn.2.2.1 q h.1).2.trans (congrArg Ω h.2))⟩⟩
  have hc : ∀ n q z, E n q z → q ∈ (D n).Q ∧ (D n).ω q ≤ d ∧ (D n).ω q = (Ω ∘ σ) z :=
    fun _ _ z h => ⟨h.1.1,h.2.trans_le (hω z),h.2⟩
  refine ⟨⟨E,hc,?_⟩,he⟩
  intro y
  obtain ⟨z,hz,h⟩ := hd y
  refine ⟨z,hz,?_⟩
  filter_upwards [h,he] with n hn hen
  obtain ⟨q,hq⟩ := hn
  exact ⟨q,(hen q _).2 hq⟩

def errorConstant (a K L : ℝ) := (∑' u, Bulk.envelope a K u) + |L|

/-- One choice of the finite transfer spectra and one limiting analytic
residue for the pressure theorem and both spin-overlap conventions. -/
def Joint (κ h m b d g a K L : ℝ) (D : ∀ n, Dispersion n)
    (Y : ∀ n, Mom n → X) (σ : Patch R → X) (Ω : X → ℝ)
    (C : ℕ → Offset → ℝ) (hR : 0 < R) : Prop :=
  ∃ (s : ∀ n, Spectrum n) (l : ℕ → ℝ) (A : Patch R → ℝ) (P : Mesh D d (Ω ∘ σ)),
    (∀ᶠ n in atTop, ∀ [NeZero n], Result κ h m b d g (D n) (l n) (s n)) ∧
    (∀ᶠ n in atTop, ∀ q z, P.samples n q z ↔ Here D Y σ n q z) ∧
    Amplitude (errorConstant a K L) d g (Ω ∘ σ) (spinF C) A ∧
    0 < A (center hR) ∧ Visible P κ h (spinF C) s l A (center hR) ∧
    Holomorphic (fun z : Patch R => z.val) A 0 ∧
    Holomorphic (fun z : Patch R => z.val) (fun y => A y / spinF C y 0) 0 ∧
    ∀ y t, |spinF C y t - A y * rate (Ω (σ y)) t| ≤
      errorConstant a K L * rate (g-d+m) t


def Comparison (κ h c L : ℝ) (D : ∀ n, Dispersion n) (Y : ∀ n, Mom n → X)
    (σ : Patch R → X) (C : ℕ → Offset → ℝ) : Prop :=
  ∀ᶠ n in atTop, ∀ [NeZero n] {lam : ℝ} {S : Spectrum n}
    (Z : Frame κ h lam S) q y, Here D Y σ n q y →
    ∀ t, 8*t ≤ n → |spinF C y t - Z.covariance q t| ≤ L * rate c n

omit [TopologicalSpace X] in
theorem from_spectrum (hdg : d < g) (hgb : g < b)
    (hgrid : Labels χ Ω x I J D Y)
    (hspec : ∃ (s : ∀ n, Spectrum n) (l : ℕ → ℝ),
      ∀ᶠ n in atTop, ∀ [NeZero n], Result κ h m b d g (D n) (l n) (s n))
    (H : Bulk.Decay a K C) (hR : 0 < R) (ha : R ≤ a)
    (hd : DifferentiableOn ℂ W (ball 0 R)) (he : ∀ z, W z.val = Ω (σ z))
    (h0 : Ω (σ (center hR)) = m) (hω : ∀ z, m ≤ Ω (σ z) ∧ Ω (σ z) ≤ d)
    (hdense : ∀ y, ∃ z : ℕ → Patch R, Tendsto z atTop (𝓝 y) ∧
      ∀ᶠ n in atTop, ∃ q, Here D Y σ n q (z n))
    (hc : 0 < c) (hcomp : Comparison κ h c L D Y σ C)
    (hrate : ∀ ε : ℝ, 0 < ε → ∀ᶠ t in atTop, rate (m+ε) t ≤ C t 0) :
    Joint κ h m b d g a K L D Y σ Ω C hR := by
  obtain ⟨s,l,hres⟩ := hspec
  obtain ⟨P,hP⟩ := hgrid.mesh (fun z => (hω z).2) hdense
  have loc : Locality P κ h (errorConstant a K L) c (spinF C) := by
    apply locality H ha hc
    filter_upwards [hcomp,hP] with n hn hp
    intro _ _ _ Z q y hq
    exact hn Z q y ((hp q y).1 hq)
  have obs := loc.observations hres
  have hr : Rates c b d g := ⟨hc,hdg.trans hgb,hdg⟩
  have hw : Continuous (Ω ∘ σ) := by
    have hv : Continuous (fun z : Patch R => W z.val) :=
      hd.continuousOn.comp_continuous continuous_subtype_val (fun z => z.property.2)
    have he' : (fun z : Patch R => (W z.val).re) = Ω ∘ σ := by
      funext z
      rw [he,Complex.ofReal_re]; rfl
    exact he' ▸ (Complex.continuous_re.comp hv)
  obtain ⟨A,hA⟩ := amplitude_exists hr hw
    (fun t => (H.continuous t).comp continuous_subtype_val) obs.approximates
  have hcenter (ε : ℝ) (hε : 0 < ε) :
      ∀ᶠ t in atTop, rate ((Ω ∘ σ) (center hR)+ε) t ≤ spinF C (center hR) t := by
    rw [Function.comp_apply,h0]
    exact (hrate ε hε).mono fun t hu => hu.trans (H.origin t)
  have hp := hA.center hdg _ hcenter
  have hconst := hp.le.trans (hA.bounds _).2.1
  have hh := hA.holomorphic hdg (tube H hR ha hd he)
  have hfrac := fraction H hR hh (hp.trans_le (hA.bounds _).2.2)
  refine ⟨s,l,A,P,hres,hP,hA,hp,?_,hh,hfrac,?_⟩
  · obtain ⟨a₀,ha₀,hnear⟩ := hA.lower hdg _ hcenter
    obtain ⟨η,hη,hq⟩ := convergence hr hA hconst ha₀
    refine ⟨a₀,ha₀,η,hη,hnear,?_,?_⟩
    · intro y hy
      exact hA.continuous.continuousAt.div ((H.continuous 0).comp
        continuous_subtype_val).continuousAt
        (ha₀.trans_le (hy.trans (hA.bounds y).2.2)).ne'
    filter_upwards [obs,hq] with n ho hq
    intro i
    exact ⟨ho.1,fun Z q y hy hw => hq y _ _ hw (ho.2 Z q y hy)⟩
  · intro y t
    exact (hA.bulk (x:=y) t).trans (mul_le_mul_of_nonneg_left
      (rate_anti (add_le_add le_rfl (hω y).1) t) hconst)


variable {θ : ℝ} {M k : ℕ}

/-- First choose a neighborhood of the simple pole. Compact active
and inactive sets then fix a positive margin. The cyclic comparison
constant is allowed to grow before choosing the two energy windows.
No contour estimate, sublaw, spectral gap or spin residue is an input. -/
theorem synthesis (hκ : 0 < κ) (hm : Ω x = m)
    (H : Pole.LawSeries p G χ x) (hreg : ∀ y, Pole.GoodDisk G y)
    (hroot : ∀ᶠ y in 𝓝 x, ContinuousAt Ω y ∧ G y (Pole.radial m Ω y) = 0)
    (hcone : Pole.Cone p M) (htilt : Pole.Tilt p θ) (hθ : 0 < θ) (hk : 1 ≤ k) :
    ∃ U ∈ 𝓝 x, ∀ I J : Set X, IsCompact I → IsCompact J → I ⊆ U → x ∉ J →
      ∃ γ : ℝ, 0 < γ ∧ ∀ᶠ B in atTop, ∀ δ ≤ γ,
      ∀ (D : ∀ n, Dispersion n) (Y : ∀ n, Mom n → X),
        Labels χ Ω x I J D Y →
        (∀ᶠ n in atTop, ∀ [NeZero n], Boxes κ h m δ B k p n) →
        ∀ d g b : ℝ, d < g → g < b → b < 2*m → b < m+δ →
        ∀ (C : ℕ → Offset → ℝ) (a K R : ℝ) (hR : 0 < R),
        Bulk.Decay a K C → R ≤ a →
        ∀ (σ : Patch R → X) (W : Plane → ℂ),
        σ (center hR) = x → (∀ z, σ z ∈ I) →
        DifferentiableOn ℂ W (ball 0 R) → (∀ z, W z.val = Ω (σ z)) →
        (∀ z, Ω (σ z) ≤ d) →
        (∀ y, ∃ z : ℕ → Patch R, Tendsto z atTop (𝓝 y) ∧
          ∀ᶠ n in atTop, ∃ q, Here D Y σ n q (z n)) →
        ∀ c L : ℝ, 0 < c → Comparison κ h c L D Y σ C →
        (∀ ε : ℝ, 0 < ε → ∀ᶠ t in atTop, rate (m+ε) t ≤ C t 0) →
        Joint κ h m b d g a K L D Y σ Ω C hR := by
  have horigin : Pole.Origin m G Ω x := by
    apply H.origin hm hreg (normalized H)
    filter_upwards [hroot] with y hy
    exact ⟨Complex.continuous_ofReal.continuousAt.comp (hy.1.sub_const m).rexp,hy.2⟩
  obtain ⟨U,hU,hmargin⟩ := horigin.grid p
  refine ⟨U ∩ {y | G y (Pole.radial m Ω y) = 0},
    inter_mem hU (hroot.mono fun _ hy => hy.2),?_⟩
  intro I J hI hJ hsub hout
  obtain ⟨γ,hγ,hgrid⟩ := hmargin I J hI hJ (fun _ hy => (hsub hy).1) hout
  refine ⟨min γ (θ/8),lt_min hγ (by positivity),?_⟩
  filter_upwards [hgrid,eventually_ge_atTop (2:ℝ)] with B hB hB'
  intro δ hδ D Y hl hbox d g b hdg hgb hb hβ C a K R hR hdec ha σ W hzero
    hactive hd he hω hdense c L hc hcomp hrate
  have hr : Pole.Renewal m δ B θ k M p :=
    ⟨H.law,hcone,htilt,hθ.le,hδ.trans (min_le_right _ _),hB',hk⟩
  have hp : Ω (σ (center hR)) = m := by rw [hzero,hm]
  have hmd := hp.symm.trans_le (hω _)
  have hg : ∀ᶠ n in atTop, ∀ [NeZero n], Pole.GridData m δ B p (D n) := by
    filter_upwards [hl] with n hn
    intro i
    exact hB δ (hδ.trans (min_le_left _ _)) n (D n)
      ⟨hn.1,Y n,hn.2.1,hn.2.2.1,hn.2.2.2.1,fun q => grid_jet H (hn.2.2.2.2 q)⟩
  have hspec := spectrum_of_boxes hκ hmd hdg hgb hb hβ hr (sublaw H) hg hbox
  have hmin (z) : m ≤ Ω (σ z) := horigin.minimum (hsub (hactive z)).2
  exact from_spectrum hdg hgb hl hspec hdec hR ha hd he hp
    (fun z => ⟨hmin z,hω z⟩) hdense hc hcomp hrate

end SpinSynthesis
#print axioms SpinSynthesis.grid_jet
#print axioms SpinSynthesis.sublaw
#print axioms SpinSynthesis.normalized
#print axioms SpinSynthesis.tube
#print axioms SpinSynthesis.locality
#print axioms SpinSynthesis.fraction
#print axioms SpinSynthesis.Labels.mesh
#print axioms SpinSynthesis.from_spectrum
#print axioms SpinSynthesis.synthesis
