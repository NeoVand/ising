import StrictShell

/-! Quantitative lift separation confines every winding on every
component to a single integer line. No regularity of the norm is used. -/
open IsingCover IsingCover.Periodic IsingCost IsingCost.Deck IsingWind IsingWind.Flat
open IsingTower ShapeSymmetry BulkBridge PeriodChain Spin Filter
open scoped Classical
noncomputable section
namespace DiagonalStrict
variable {A B J : Type*} [NormedAddCommGroup A] [AddCommGroup B]
  {Λ Δ : AddSubgroup A} {Γ : AddSubgroup B} {ι : B →+ A}
  {d : J → B} {ω : Mask ((B ⧸ Γ) × J)} {x y : B} {v : A} {K : Set A} {r : ℝ}

theorem lift_step (hs : Separate Δ K v r) (hΛ : Λ ≤ Δ)
    {x y : A} {l l' : Λ} (hx : CloseTo K (4*r) (x-l)) (hy : CloseTo K (4*r) (y-l'))
    (hd : ‖x-y‖ ≤ r) : ∃ a : ℤ, (l':A)-l = a • v := by
  obtain ⟨u,hu,hxu⟩ := hx
  obtain ⟨w,hw,hyw⟩ := hy
  have he : ‖u-w-((l':A)-l)‖ ≤ 32*r := by
    rw [show u-w-((l':A)-l) = ((x-y)+(y-l'-w))-(x-l-u) by abel]
    exact (norm_sub_le _ _).trans
      (by linarith [norm_add_le (x-y) (y-l'-w),norm_nonneg (x-y)])
  rcases hs u hu w hw _ (Δ.sub_mem (hΛ l'.2) (hΛ l.2)) he with h|h|h
  · exact ⟨0,by simp [h]⟩
  · exact ⟨1,by simpa using h⟩
  exact ⟨-1,by simpa using h⟩

theorem lift_path (hs : Separate Δ K v r) (hΛ : Λ ≤ Δ)
    (hd : ∀ i, ‖ι (d i)‖ ≤ r) (hr : 0 < r)
    (hc : ∀ x, Loops ι d ω x → InSheet Λ K (4*r) (ι x))
    (p : Steps Γ d ω x y) (hx : Loops ι d ω x) :
    ∀ l l' : Λ, CloseTo K (4*r) (ι x-l) → CloseTo K (4*r) (ι y-l') →
      ∃ a : ℤ, (l':A)-l = a • v := by
  induction p with
  | nil => exact fun _ _ h k => lift_step hs hΛ h k (by simpa using hr.le)
  | edge x i he =>
    exact fun _ _ h k => lift_step hs hΛ h k (by simpa [map_add] using hd i)
  | rev p ih =>
    intro l l' hl hl'
    obtain ⟨a,ha⟩ := ih (hx.follow p.rev) l' l hl' hl
    exact ⟨-a,by rw [neg_smul,← ha,neg_sub]⟩
  | join p _ ih ij =>
    intro l l' hl hl'
    obtain ⟨m,hm⟩ := hc _ (hx.follow p)
    obtain ⟨a,ha⟩ := ih hx l m hl hm
    obtain ⟨b,hb⟩ := ij (hx.follow p) m l' hm hl'
    exact ⟨b+a,by rw [add_smul,← ha,← hb,sub_add_sub_cancel]⟩

theorem protected_windings {H T : Type*} [AddCommGroup H] [MetricSpace T]
    {D : Deck Λ T H} {P : Λ → Prop} {L : ℝ}
    (hr : 0 < r) (hΛ : Λ ≤ Δ) (hd : ∀ i, ‖ι (d i)‖ ≤ r)
    (hper : ∀ t ∈ Γ, ι t ∈ Λ)
    (hb : Buffered D.Q Δ P L r (4*r) (support D ι d ω)) :
    ∃ v : Λ, P v ∧ ‖(v:A)‖ ≤ L+r ∧
    ∀ x, ∀ t ∈ Γ, Steps Γ d ω x (x+t) → ∃ a : ℤ, ι t = a • (v:A) := by
  obtain ⟨v,hv,he,K,hs,hc⟩ := hb
  have hn (x) (hx : Loops ι d ω x) : InSheet Λ K (4*r) (ι x) := by
    obtain ⟨z,hz,hd⟩ := hc _ ⟨x,hx,rfl⟩
    obtain ⟨l,hl⟩ := D.approx _ _ _ hd
    exact ⟨l,z,hz,hl⟩
  refine ⟨v,hv,he,?_⟩
  intro x t ht h
  by_cases h0 : ι t = 0
  · exact ⟨0,by simp [h0]⟩
  have hx : Loops ι d ω x := ⟨t,ht,h0,h⟩
  obtain ⟨l,hl⟩ := hn x hx
  let w : Λ := ⟨ι t,hper t ht⟩
  have hw : CloseTo K (4*r) (ι (x+t)-((l+w:Λ):A)) := by
    rw [map_add,AddSubgroup.coe_add,show (w:A) = ι t from rfl,add_sub_add_right_eq_sub]
    exact hl
  obtain ⟨a,ha⟩ := lift_path hs hΛ hd hr hn h hx l _ hl hw
  rw [AddSubgroup.coe_add,add_sub_cancel_left] at ha
  exact ⟨a,ha⟩

end DiagonalStrict
#print axioms DiagonalStrict.lift_path
#print axioms DiagonalStrict.protected_windings
