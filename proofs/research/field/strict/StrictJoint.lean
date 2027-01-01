import StrictRankPhysical

/-! The full-cost upper estimate for a simultaneous pair of parities. -/
open IsingCover IsingCover.Periodic IsingCost IsingTower IsingWind IsingWind.Flat
open ShapeSymmetry BulkBridge PeriodChain Spin Filter
open scoped Classical
noncomputable section
namespace DiagonalStrict
variable {p k h : ℝ} (hp : Regime p (bond k) (activity k h))

variable {Γ : AddSubgroup Cubic} [Γ.FiniteIndex] (c b : Character Γ)
  [∀ n, Fintype (Cubic ⧸ family Γ n)] [∀ n, DecidableEq (Cubic ⧸ family Γ n)]

theorem pair_upper (hh : 0 ≤ h)
    (hmin : ∀ x ∈ Γ, c.bit x = true → b.bit x = true →
      (physical hp).ξ face ≤ (physical hp).ξ x) {a : ℝ} (ha' : a < (physical hp).ξ face) :
    ∀ᶠ n in atTop,
      (Mesh.graphs (family Γ) TilePressure.axis (fun _ => k) h n).prob
        (marks hp c b n) ≤
      IsingTower.scale a n := by
  let F := embedding hp Γ
  let X := cell hp Γ
  let C := push hp c
  let B := push hp b
  let D := duo X C B
  let M := dualMesh F X C B TilePressure.axis
  let P := fun t : periods hp Γ => C.bit t = true ∧ B.bit t = true
  have hv : 0 < Γ.index := Nat.pos_of_ne_zero AddSubgroup.FiniteIndex.index_ne_zero
  have hs := scaling F X C (d:=TilePressure.axis) (physical_metric hp Γ)
    (by exact_mod_cast hv : 0 < (Γ.index:ℝ)) counts
  obtain ⟨r,ha⟩ := (HardPin.local_spin hp Γ hh C).analytic hs
  have hcard : Fintype.card (ZMod 2 × ZMod 2) ≤ 2^2 := by
    rw [Fintype.card_prod,ZMod.card]
    decide
  have hP (t) (ht : P t) : (physical hp).ξ face ≤ ‖(t:Ambient hp)‖ := by
    obtain ⟨v,hv,he⟩ := AddSubgroup.mem_map.mp t.2
    change (point hp) v = _ at he
    change c.bit (Function.invFun (point hp) t) = true ∧
      b.bit (Function.invFun (point hp) t) = true at ht
    rw [← he,Function.leftInverse_invFun (point_inj hp)] at ht
    rw [← he,point_norm]
    exact hmin v hv ht.1 ht.2
  have he := M.upper (fun _ => k) h ha hcard hP ha'
  filter_upwards [he,ha.ferromagnetic] with n hn hk
  refine le_trans ((Mesh.graphs (family Γ) TilePressure.axis (fun _ => k) h n).prob_mono hk ?_) hn
  rintro ω ⟨hc,hb⟩
  obtain ⟨R,hR,_⟩ := dual_selection F X C B hc hb
  exact ⟨R,hR,trivial⟩

theorem cube_joint
    [∀ n, Fintype (Cubic ⧸ family (⊤ : AddSubgroup Cubic) n)]
    [∀ n, DecidableEq (Cubic ⧸ family (⊤ : AddSubgroup Cubic) n)]
    (hh : 0 ≤ h) (i j : Fin 3) (hne : i ≠ j) {a : ℝ}
    (ha : a < (physical hp).ξ face) :
    ∀ᶠ n in atTop,
      (Mesh.graphs (family ⊤) TilePressure.axis (fun _ => k) h n).prob
        (marks hp (axisBit i) (axisBit j) n) ≤ IsingTower.scale a n :=
  pair_upper hp _ _ hh (fun x _ => two_odd hp i j hne x) ha

end DiagonalStrict
#print axioms DiagonalStrict.pair_upper
#print axioms DiagonalStrict.cube_joint
