import StrictSupport

/-! Exponential localization for every pair of parity tests on the
physical periodic spin graphs. The ambient lattice for separation is
always the full cubic one, even on an intermediate cover. -/
open IsingCover IsingCover.Periodic IsingCost IsingTower IsingWind IsingWind.Flat
open ShapeSymmetry BulkBridge PeriodChain Spin Filter
open scoped Classical
noncomputable section
namespace DiagonalStrict
variable {p k h : ℝ} (hp : Regime p (bond k) (activity k h))

def radius₀ : ℝ := min (Real.log 2/8)
  ((2*spinMass k h - (physical hp).ξ face)/66)

theorem radius_ok (hh : 0 ≤ h) :
    0 < radius₀ hp ∧ radius₀ hp ≤ Real.log 2/8 ∧
    (physical hp).ξ face + 65*radius₀ hp < 2*spinMass k h := by
  have hd := (strict hp hh).2
  have hl := Real.log_pos (show (1:ℝ) < 2 by norm_num)
  unfold radius₀
  exact ⟨lt_min (by positivity) (by linarith),min_le_left _ _,by
    linarith only [hd,min_le_right (Real.log 2/8) ((2*spinMass k h - (physical hp).ξ face)/66)]⟩

theorem full_systole : ∀ w ∈ periods hp ⊤, w ≠ 0 → spinMass k h ≤ ‖w‖ := by
  intro w hw hn
  obtain ⟨v,_,rfl⟩ := AddSubgroup.mem_map.mp hw
  change axialMass _ _ ≤ _
  rw [point_norm,← on_axis hp]
  exact cube_min hp _ (fun hv => hn (by rw [hv,map_zero]))

variable {Γ : AddSubgroup Cubic} [Γ.FiniteIndex] (c b : Character Γ)

def marks (n : ℕ) (ω : Mask ((Cubic ⧸ family Γ n) × Fin 3)) :=
  (pull (embedding hp Γ) (push hp c) n).Winding TilePressure.axis ω ∧
  (pull (embedding hp Γ) (push hp b) n).Winding TilePressure.axis ω

def protectedSet (n : ℕ) (ω : Mask ((Cubic ⧸ family Γ n) × Fin 3)) :=
  let D := duo (cell hp Γ) (push hp c) (push hp b)
  Buffered D.Q (periods hp ⊤) (fun t => (push hp c).bit t = true ∧ (push hp b).bit t = true)
    ((physical hp).ξ face) (radius₀ hp) (4*radius₀ hp)
    (support D (scaled (point hp) n) TilePressure.axis ω)

variable [∀ n, Fintype (Cubic ⧸ family Γ n)] [∀ n, DecidableEq (Cubic ⧸ family Γ n)]

theorem localize (hh : 0 ≤ h)
    (hmin : ∀ x ∈ Γ, c.bit x = true → b.bit x = true →
      (physical hp).ξ face ≤ (physical hp).ξ x) :
    ∃ η > 0, ∀ᶠ n in atTop,
      (Mesh.graphs (family Γ) TilePressure.axis (fun _ => k) h n).prob
        (fun ω => marks hp c b n ω ∧ ¬ protectedSet hp c b n ω) ≤
      scale ((physical hp).ξ face+η) n := by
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
  obtain ⟨a,ha⟩ := (HardPin.local_spin hp Γ hh C).analytic hs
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
  have hsub : periods hp Γ ≤ periods hp ⊤ := AddSubgroup.map_mono le_top
  obtain ⟨hρ,hδ,hL⟩ := radius_ok hp hh
  obtain ⟨η,hη,he⟩ := M.buffer_rate (fun _ => k) h ha hcard hP hsub
    (full_systole hp) hρ hδ hL
  refine ⟨η,hη,?_⟩
  filter_upwards [he,ha.ferromagnetic] with n hn hk
  refine le_trans ((Mesh.graphs (family Γ) TilePressure.axis (fun _ => k) h n).prob_mono hk ?_) hn
  rintro ω ⟨⟨hc,hb⟩,hu⟩
  obtain ⟨R,hR,hr⟩ := dual_selection F X C B hc hb
  refine ⟨R,hR,?_⟩
  dsimp only
  rw [hr]
  exact hu

theorem cover_localize (hh : 0 ≤ h) (hΓ : Γ ≤ D₃) :
    ∃ η > 0, ∀ᶠ n in atTop,
      (Mesh.graphs (family Γ) TilePressure.axis (fun _ => k) h n).prob
        (fun ω => marks hp c c n ω ∧ ¬ protectedSet hp c c n ω) ≤
      scale ((physical hp).ξ face+η) n := by
  refine localize hp c c hh ?_
  intro x hx ho _
  exact face_min hp x (hΓ hx) (by rintro rfl;rw [c.zero] at ho; contradiction)

def axisBit (i : Fin 3) : Character (⊤ : AddSubgroup Cubic) where
  bit x := decide (x i % 2 = 1)
  sub := by
    intro x _ y _
    rw [Pi.sub_apply]
    by_cases hx : x i % 2 = 1 <;> by_cases hy : y i % 2 = 1 <;>
      simp [hx,hy] <;> omega
  nonzero := ⟨(fun _ => 1),by trivial,by simp⟩

theorem two_odd (i j : Fin 3) (hne : i ≠ j) (x : Cubic)
    (hi : (axisBit i).bit x = true) (hj : (axisBit j).bit x = true) :
    (physical hp).ξ face ≤ (physical hp).ξ x := by
  simp only [axisBit,decide_eq_true_eq] at hi hj
  rw [← ShapeSymmetry.triple x]
  change ρ hp 1 1 0 ≤ ρ hp (x 0) (x 1) (x 2)
  fin_cases i <;> fin_cases j <;> simp at hne hi hj
  · exact ShapeSymmetry.both hp _ (by omega) (by omega)
  · rw [← yz hp (x 0) (x 1) (x 2)]; exact ShapeSymmetry.both hp _ (by omega) (by omega)
  · exact ShapeSymmetry.both hp _ (by omega) (by omega)
  · rw [← xz hp (x 0) (x 1) (x 2)]; exact ShapeSymmetry.both hp _ (by omega) (by omega)
  · rw [← yz hp (x 0) (x 1) (x 2)]; exact ShapeSymmetry.both hp _ (by omega) (by omega)
  · rw [← xz hp (x 0) (x 1) (x 2)]; exact ShapeSymmetry.both hp _ (by omega) (by omega)

theorem cube_localize
    [∀ n, Fintype (Cubic ⧸ family (⊤ : AddSubgroup Cubic) n)]
    [∀ n, DecidableEq (Cubic ⧸ family (⊤ : AddSubgroup Cubic) n)]
    (hh : 0 ≤ h) (i j : Fin 3) (hne : i ≠ j) :
    ∃ η > 0, ∀ᶠ n in atTop,
      (Mesh.graphs (family ⊤) TilePressure.axis (fun _ => k) h n).prob
        (fun ω => marks hp (axisBit i) (axisBit j) n ω ∧
          ¬ protectedSet hp (axisBit i) (axisBit j) n ω) ≤
      IsingTower.scale ((physical hp).ξ face+η) n :=
  localize hp _ _ hh (fun x _ => two_odd hp i j hne x)

end DiagonalStrict
#print axioms DiagonalStrict.cube_localize
#print axioms DiagonalStrict.radius_ok
#print axioms DiagonalStrict.full_systole
#print axioms DiagonalStrict.localize
#print axioms DiagonalStrict.cover_localize
