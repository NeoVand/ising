import StrictRank

/-! Simultaneous parity on the cube or an odd parity on any even-sum
cover forces one common face direction, with a strict exponential gain
for exceptions on the actual periodic Ising graph. -/
open IsingCover IsingCover.Periodic IsingCost IsingWind IsingWind.Flat
open IsingTower ShapeSymmetry BulkBridge PeriodChain Spin Filter
open scoped Classical
noncomputable section
namespace DiagonalStrict

variable {p k h : ℝ} (hp : Regime p (bond k) (activity k h)) {Γ : AddSubgroup Cubic}
  [Γ.FiniteIndex] (c b : Character Γ)

def oneFace (c b : Character Γ) (n : ℕ)
    (ω : Mask ((Cubic ⧸ family Γ n) × Fin 3)) :=
  ∃ v ∈ Γ, FaceVector v ∧ c.bit v = true ∧ b.bit v = true ∧
    ∀ x, ∀ t ∈ family Γ n, Steps _ TilePressure.axis ω x (x+t) →
      ∃ a : ℤ, t = a • (n • v)

omit [Γ.FiniteIndex] in
theorem oneFace_of_protected (hh : 0 ≤ h)
    (hface : ∀ v ∈ Γ, c.bit v = true → b.bit v = true →
      (physical hp).ξ v < 2*spinMass k h → FaceVector v) {n : ℕ} (hn : 0 < n)
    (hd : ∀ i, ‖scaled (point hp) n (TilePressure.axis i)‖ ≤ radius₀ hp)
    {ω : Mask ((Cubic ⧸ family Γ n) × Fin 3)} (hu : protectedSet hp c b n ω) :
    oneFace c b n ω := by
  have hsub : periods hp Γ ≤ periods hp ⊤ := AddSubgroup.map_mono le_top
  obtain ⟨hρ,_,hL⟩ := radius_ok hp hh
  obtain ⟨w,⟨hc,hb⟩,hw,hall⟩ := protected_windings
    (D:=duo (cell hp Γ) (push hp c) (push hp b)) (ω:=ω)
    (P:=fun t => (push hp c).bit t = true ∧ (push hp b).bit t = true)
    hρ hsub hd (fun _ => (embedding hp Γ).period) hu
  obtain ⟨v,hv,he⟩ := AddSubgroup.mem_map.mp w.2
  change (point hp) v = _ at he
  change c.bit (Function.invFun (point hp) w) = true at hc
  change b.bit (Function.invFun (point hp) w) = true at hb
  rw [← he,Function.leftInverse_invFun (point_inj hp)] at hc hb
  rw [← he,point_norm] at hw
  refine ⟨v,hv,hface v hv hc hb (by linarith),hc,hb,?_⟩
  intro x t ht p
  obtain ⟨a,ha⟩ := hall x t ht p
  obtain ⟨u,_,rfl⟩ := mem_family.mp ht
  rw [scaled_period,← he,← map_zsmul] at ha
  have hu := point_inj hp ha
  exact ⟨a,by rw [hu,size_eq hn,smul_comm]⟩

variable [∀ n, Fintype (Cubic ⧸ family Γ n)] [∀ n, DecidableEq (Cubic ⧸ family Γ n)]

theorem pair_rank (hh : 0 ≤ h)
    (hmin : ∀ x ∈ Γ, c.bit x = true → b.bit x = true →
      (physical hp).ξ face ≤ (physical hp).ξ x)
    (hface : ∀ v ∈ Γ, c.bit v = true → b.bit v = true →
      (physical hp).ξ v < 2*spinMass k h → FaceVector v) :
    ∃ η > 0, ∀ᶠ n in atTop,
      (Mesh.graphs (family Γ) TilePressure.axis (fun _ => k) h n).prob
        (fun ω => marks hp c b n ω ∧ ¬ oneFace c b n ω) ≤
      IsingTower.scale ((physical hp).ξ face+η) n := by
  obtain ⟨η,hη,ht⟩ := localize hp c b hh hmin
  have hd := scaled_small (point hp) TilePressure.axis _ (radius_ok hp hh).1
  have hk : 0 < k := by
    have h' := hp.interaction
    rw [Spin.bond,sub_pos,Real.one_lt_exp_iff] at h'
    linarith
  refine ⟨η,hη,?_⟩
  filter_upwards [ht,hd,eventually_gt_atTop (0:ℕ)] with n ht hd hn
  refine le_trans ((Mesh.graphs (family Γ) TilePressure.axis (fun _ => k) h n).prob_mono
    (fun _ => hk.le) ?_) ht
  exact fun _ h => ⟨h.1,fun q => h.2 (oneFace_of_protected hp c b hh hface hn hd q)⟩

theorem cover_rank (hh : 0 ≤ h) (hΓ : Γ ≤ D₃) :
    ∃ η > 0, ∀ᶠ n in atTop,
      (Mesh.graphs (family Γ) TilePressure.axis (fun _ => k) h n).prob
        (fun ω => marks hp c c n ω ∧ ¬ oneFace c c n ω) ≤
      IsingTower.scale ((physical hp).ξ face+η) n := by
  apply pair_rank hp c c hh
  · intro x hx ho _
    exact face_min hp x (hΓ hx) (by rintro rfl;rw [c.zero] at ho; contradiction)
  intro v hv ho _
  exact small_even hp hh (hΓ hv) (by rintro rfl;rw [c.zero] at ho; contradiction)

theorem cube_rank
    [∀ n, Fintype (Cubic ⧸ family (⊤ : AddSubgroup Cubic) n)]
    [∀ n, DecidableEq (Cubic ⧸ family (⊤ : AddSubgroup Cubic) n)]
    (hh : 0 ≤ h) (i j : Fin 3) (hne : i ≠ j) :
    ∃ η > 0, ∀ᶠ n in atTop,
      (Mesh.graphs (family ⊤) TilePressure.axis (fun _ => k) h n).prob
        (fun ω => marks hp (axisBit i) (axisBit j) n ω ∧
          ¬ oneFace (axisBit i) (axisBit j) n ω) ≤
      IsingTower.scale ((physical hp).ξ face+η) n :=
  pair_rank hp _ _ hh (fun x _ => two_odd hp i j hne x)
    (fun _ _ => small_pair hp hh hne)

end DiagonalStrict
#print axioms DiagonalStrict.oneFace_of_protected
#print axioms DiagonalStrict.pair_rank
#print axioms DiagonalStrict.cover_rank
#print axioms DiagonalStrict.cube_rank
