import StrictWalk

/-! An anchored walk with a prescribed integer period has the full
diagonal rate, even on the cube where the shortest period is cheaper. -/
open IsingCover IsingCover.Periodic IsingCost IsingWind IsingWind.Flat
open IsingTower ShapeSymmetry BulkBridge PeriodChain Spin Filter
open scoped Classical
noncomputable section
namespace DiagonalStrict

variable {p k h : ℝ} (hp : Regime p (bond k) (activity k h))
    {Γ : AddSubgroup Cubic} [Γ.FiniteIndex] (c b : Character Γ)
    [∀ n, Fintype (Cubic ⧸ family Γ n)] [∀ n, DecidableEq (Cubic ⧸ family Γ n)]

omit [Γ.FiniteIndex] [∀ n, Fintype (Cubic ⧸ family Γ n)]
  [∀ n, DecidableEq (Cubic ⧸ family Γ n)] in
theorem parity_lift {v : Cubic} (hv : v ∈ Γ) (hc : c.bit v = true)
    (n : ℕ) (hn : 0 < n) :
    n • v ∈ family Γ n ∧ (pull (embedding hp Γ) (push hp c) n).bit (n • v) = true := by
  refine ⟨mem_family.mpr ⟨v,hv,by rw [size_eq hn]⟩,?_⟩
  change c.bit (Function.invFun (point hp) (scaled (point hp) n (n • v))) = true
  rw [show n • v = size n • v by rw [size_eq hn],scaled_period,
    Function.leftInverse_invFun (point_inj hp)]
  exact hc

theorem exact_joint (hh : 0 ≤ h)
    (hmin : ∀ x ∈ Γ, c.bit x = true → b.bit x = true →
      (physical hp).ξ face ≤ (physical hp).ξ x)
    {v : Cubic} (hv : v ∈ Γ) (hf : FaceVector v)
    (hc : c.bit v = true) (hb : b.bit v = true) :
    Rate (fun n => (Mesh.graphs (family Γ) TilePressure.axis (fun _ => k) h n).prob
      (fun ω => Steps _ TilePressure.axis ω 0 (n • v))) ((physical hp).ξ face) ∧
    Rate (fun n => (Mesh.graphs (family Γ) TilePressure.axis (fun _ => k) h n).prob
      (marks hp c b n)) ((physical hp).ξ face) := by
  let F := embedding hp Γ
  let X := cell hp Γ
  let C := push hp c
  let M := mesh F X C TilePressure.axis
  let G := Mesh.graphs (family Γ) TilePressure.axis (fun _ => k) h
  have hv' : 0 < Γ.index := Nat.pos_of_ne_zero AddSubgroup.FiniteIndex.index_ne_zero
  have hs := scaling F X C (d:=TilePressure.axis) (physical_metric hp Γ)
    (by exact_mod_cast hv' : 0 < (Γ.index:ℝ)) counts
  have hl := HardPin.local_spin hp Γ hh C
  obtain ⟨a,ha⟩ := hl.analytic hs
  have he : ∀ᶠ n in atTop,
      (G n).prob (fun ω => Steps _ TilePressure.axis ω 0 (n • v)) ≤
      (G n).prob (marks hp c b n) := by
    filter_upwards [ha.ferromagnetic,eventually_gt_atTop (0:ℕ)] with n hk hn
    obtain ⟨hm,ht⟩ := parity_lift hp c hv hc n hn
    obtain ⟨_,hu⟩ := parity_lift hp b hv hb n hn
    apply (G n).prob_mono hk
    intro ω hw
    exact ⟨⟨0,n • v,hm,ht,by simpa using hw⟩,⟨0,n • v,hm,hu,by simpa using hw⟩⟩
  have hu := @pair_upper p k h hp Γ _ c b _ _ hh hmin
  have hd (b' : ℝ) (h' : (physical hp).ξ face < b') : ∀ᶠ n in atTop,
      IsingTower.scale b' n ≤ (G n).prob (fun ω => Steps _ TilePressure.axis ω 0 (n • v)) := by
    have ho : ∀ᶠ n in atTop, n • v ∈ family Γ n ∧ (pull F C n).bit (n • v) = true := by
      filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
      exact parity_lift hp c hv hc n hn
    exact lower_winding M (fun _ => k) h ha hh hs.faithful ho (hs.shrink v)
      (hl.axis hs v) ((face_cost hp hf).trans_lt h')
  refine ⟨⟨?_,hd⟩,⟨?_,?_⟩⟩
  · intro b' h'
    filter_upwards [he,hu h'] with n he hu
    exact he.trans hu
  · exact fun _ hb => hu hb
  intro b' h'
  filter_upwards [he,hd b' h'] with n he hd
  exact hd.trans he

theorem face_joint
    [∀ n, Fintype (Cubic ⧸ family (⊤ : AddSubgroup Cubic) n)]
    [∀ n, DecidableEq (Cubic ⧸ family (⊤ : AddSubgroup Cubic) n)]
    (hh : 0 ≤ h) :
    Rate (fun n => (Mesh.graphs (family ⊤) TilePressure.axis (fun _ => k) h n).prob
      (fun ω => Steps _ TilePressure.axis ω 0 (n • face))) ((physical hp).ξ face) ∧
    Rate (fun n => (Mesh.graphs (family ⊤) TilePressure.axis (fun _ => k) h n).prob
      (marks hp (axisBit 0) (axisBit 1) n)) ((physical hp).ξ face) :=
  exact_joint hp _ _ hh (fun x _ => two_odd hp 0 1 (by decide) x)
    (by trivial) ⟨by decide,by decide,by decide,by decide⟩ (by decide) (by decide)

end DiagonalStrict
#print axioms DiagonalStrict.exact_joint
#print axioms DiagonalStrict.face_joint
