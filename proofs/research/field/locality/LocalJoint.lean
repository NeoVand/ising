import LocalBudget
import GlueBoxes
import LocalWitness

/-! Positive-field specialization of SpinSynthesis. The bulk covariance
is the one constructed from the cubic Hamiltonian. Conditional inputs
are stated on the physical tori, open words, and the renewal series. -/
noncomputable section
open Filter Topology Real Finset Metric IsingBand WindingBand IsingCyclic SpinOverlap SpinSynthesis
open scoped Classical
namespace FieldParity.Local
variable {X : Type} [TopologicalSpace X] {G : X → ℂ → ℂ} {χ : X → Offset → ℂ}
  {x : X} {Ω : X → ℝ} {p : Pole.Law}
variable {R a K L c m : ℝ} {W : Plane → ℂ} {C : ℕ → Offset → ℝ}
variable {κ h b d g : ℝ} {D : ∀ n, Dispersion n}
variable {I J : Set X} {Y : ∀ n, Mom n → X} {σ : Patch R → X}

omit [TopologicalSpace X] in
theorem with_visibility (hdg : d < g) (hgb : g < b)
    (hgrid : Labels χ Ω x I J D Y)
    (hspec : ∃ (s : ∀ n, Spectrum n) (l : ℕ → ℝ),
      ∀ᶠ n in atTop, ∀ [NeZero n], Result κ h m b d g (D n) (l n) (s n))
    (H : Bulk.Decay a K C) (hR : 0 < R) (ha : R ≤ a)
    (hd : DifferentiableOn ℂ W (ball 0 R)) (he : ∀ z, W z.val = Ω (σ z))
    (hω : ∀ z, m ≤ Ω (σ z) ∧ Ω (σ z) ≤ d)
    (hdense : ∀ y, ∃ z : ℕ → Patch R, Tendsto z atTop (𝓝 y) ∧
      ∀ᶠ n in atTop, ∃ q, Here D Y σ n q (z n))
    (hc : 0 < c) (hcomp : Comparison κ h c L D Y σ C)
    (visible : ∀ {D' : ℝ} {A : Patch R → ℝ}, Amplitude D' d g (Ω ∘ σ) (spinF C) A →
        0 < A (center hR)) :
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
  have hp := visible hA
  have hconst := hp.le.trans (hA.bounds _).2.1
  have hh := hA.holomorphic hdg (tube H hR ha hd he)
  have hfrac := fraction H hR hh (hp.trans_le (hA.bounds _).2.2)
  refine ⟨s,l,A,P,hres,hP,hA,hp,?_,hh,hfrac,?_⟩
  · let a₀ := A (center hR) / 2
    have ha₀ : 0 < a₀ := half_pos hp
    have hnear : ∀ᶠ y in 𝓝 (center hR), a₀ ≤ A y :=
      (hA.continuous.continuousAt.eventually (lt_mem_nhds (half_lt_self hp))).mono
        fun _ hy => le_of_lt hy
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
theorem from_geometry (hκ : 0 < κ) (hh : 0 < h) 
    (hwords : ∀ t, 0 < t → ∀ u, Nonempty (Witnesses p κ h m t u)) (hm : Ω x = m)
    (H : Pole.LawSeries p G χ x) (hreg : ∀ y, Pole.GoodDisk G y)
    (hroot : ∀ᶠ y in 𝓝 x, ContinuousAt Ω y ∧ G y (Pole.radial m Ω y) = 0)
    (hcone : Pole.Cone p M) (htilt : Pole.Tilt p θ) (hθ : 0 < θ) (hk : 1 ≤ k) :
    ∃ U ∈ 𝓝 x, ∀ I J : Set X, IsCompact I → IsCompact J → I ⊆ U → x ∉ J →
      ∃ γ : ℝ, 0 < γ ∧ γ < log (cosh (2*h)) ∧ ∀ᶠ B in atTop, ∀ δ ≤ γ,
      ∀ (D : ∀ n, Dispersion n) (Y : ∀ n, Mom n → X),
        Labels χ Ω x I J D Y →
        (∀ᶠ n in atTop, ∀ [NeZero n], FieldGlue.Boxes κ h m δ B k p n) →
        ∀ d g b : ℝ, d < g → g < b → b < 2*m → b < m+δ →
        ∀ (R : ℝ) (hR : 0 < R), R ≤ speed h →
        ∀ (σ : Patch R → X) (W : Plane → ℂ),
        σ (center hR) = x → (∀ z, σ z ∈ I) →
        DifferentiableOn ℂ W (ball 0 R) → (∀ z, W z.val = Ω (σ z)) →
        (∀ z, Ω (σ z) ≤ d) →
        (∀ y, ∃ z : ℕ → Patch R, Tendsto z atTop (𝓝 y) ∧
          ∀ᶠ n in atTop, ∃ q, Here D Y σ n q (z n)) →
        ∀ c L : ℝ, 0 < c → c ≤ speed h → FiniteMatch κ h c L D Y σ →
        Joint κ h m b d g (speed h) 2 (major h + 1 + L) D Y σ Ω (corr κ h) hR := by
  have ho := witnesses_open hκ.le hh.le hwords
  have horigin : Pole.Origin m G Ω x := by
    apply H.origin hm hreg (normalized H)
    filter_upwards [hroot] with y hy
    exact ⟨Complex.continuous_ofReal.continuousAt.comp (hy.1.sub_const m).rexp,hy.2⟩
  obtain ⟨U,hU,hmargin⟩ := horigin.grid p
  refine ⟨U ∩ {y | G y (Pole.radial m Ω y) = 0},
    inter_mem hU (hroot.mono fun _ hy => hy.2),?_⟩
  intro I J hI hJ hsub hout
  obtain ⟨γ,hγ,hgrid⟩ := hmargin I J hI hJ (fun _ hy => (hsub hy).1) hout
  have hs := speed_pos hh
  refine ⟨min (min γ (θ/8)) (speed h),lt_min (lt_min hγ (by positivity)) hs,?_,?_⟩
  · apply lt_of_le_of_lt (min_le_right _ _)
    unfold speed at *
    linarith
  filter_upwards [hgrid,eventually_ge_atTop (2:ℝ)] with B hB hB'
  intro δ hδ D Y hl hbox d g b hdg hgb hb hβ R hR ha σ W hzero
    hactive hd he hω hdense c L hc hspeed hmatch
  have hδ := hδ.trans (min_le_left _ _)
  have hr : Pole.Renewal m δ B θ k M p :=
    ⟨H.law,hcone,htilt,hθ.le,hδ.trans (min_le_right _ _),hB',hk⟩
  have hp : Ω (σ (center hR)) = m := by rw [hzero,hm]
  have hmd := hp.symm.trans_le (hω _)
  have hg : ∀ᶠ n in atTop, ∀ [NeZero n], Pole.GridData m δ B p (D n) := by
    filter_upwards [hl] with n hn
    intro i
    exact hB δ (hδ.trans (min_le_left _ _)) n (D n)
      ⟨hn.1,Y n,hn.2.1,hn.2.2.1,hn.2.2.2.1,fun q => grid_jet H (hn.2.2.2.2 q)⟩
  have boxes : ∀ᶠ n in atTop, ∀ [NeZero n], IsingCyclic.Boxes κ h m δ B k p n := by
    filter_upwards [hbox,eventually_ge_atTop (3:ℕ)] with n hn hn'
    intro _
    exact (hn).cyclic hκ hh hn' H.law (sublaw H)
  have hspec := spectrum_of_boxes hκ hmd hdg hgb hb hβ hr (sublaw H) hg boxes
  have hmin (z) : m ≤ Ω (σ z) := horigin.minimum (hsub (hactive z)).2
  refine with_visibility hdg hgb hl hspec (physical_decay hκ.le hh) hR ha hd he
    (fun z => ⟨hmin z,hω z⟩) hdense hc (comparison hκ.le hh hspeed hmatch) ?_
  exact fun hA => visible hR hκ.le hh hdg hp H.law H.probability ho hA

end FieldParity.Local
#print axioms FieldParity.Local.with_visibility
#print axioms FieldParity.Local.from_geometry
