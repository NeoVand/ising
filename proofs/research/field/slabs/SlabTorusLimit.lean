import SlabTorusRate

/-! Estimates on an arbitrary rectangular cubic torus with arbitrary seam displacement. -/
noncomputable section
namespace FieldParity.Local.Zero
open Finset IsingCover Real Filter Topology IsingWind.Flat TilePressure
open FieldGlue.Box FieldGlue.Close
open scoped Classical
variable {κ h : ℝ} {t a b R d : ℕ} [NeZero t] [NeZero a] [NeZero b]


def torusC (κ h : ℝ) (x : Cubic) (n : ℕ) :=
  if hn : n = 0 then 0 else
    letI : NeZero n := ⟨hn⟩
    (lattice n (0:Plane n n) κ h).covariance (torusMove (0:Plane n n) (0:Pt n n n) x) 0

def torusMoment (κ h : ℝ) (A : Finset Cubic) (n : ℕ) :=
  if hn : n = 0 then 0 else
    letI : NeZero n := ⟨hn⟩
    avg (lattice n (0:Plane n n) κ h) (A.image (torusMove 0 (0:Pt n n n)))

theorem torusMoment_limit (hk : 0 ≤ κ) (hh : 0 < h) (A : Finset Cubic) :
    Tendsto (torusMoment κ h A) atTop (𝓝 (bulk h (cubicK κ) A)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨L,hL⟩ := uniform_window hk hh A he
  filter_upwards [eventually_gt_atTop L] with n hn
  have hv : n ≠ 0 := by omega
  let _ : NeZero n := ⟨hv⟩
  rw [Real.dist_eq,torusMoment,dite_eq_right hv]
  exact hL hn hn hn 0 0

theorem torus_decomp (κ h : ℝ) (x : Cubic) :
    ∀ᶠ n in atTop, torusC κ h x n =
      torusMoment κ h (pair x 0) n - torusMoment κ h {x} n * torusMoment κ h {0} n := by
  let r := (radius x).toNat
  have hx : x ∈ cube r := (cube_mem _ _).mpr (Int.self_le_toNat _)
  filter_upwards [eventually_gt_atTop (2*r)] with n hn
  have hv : n ≠ 0 := by omega
  let _ : NeZero n := ⟨hv⟩
  let f := torusMove 0 (0:Pt n n n)
  have hz : f 0 = 0 := move_zero _ _
  have hm : (pair x 0).image f = pair (f x) 0 := by
    by_cases he : x = 0
    · simp [he,hz,pair]
    have hy : f x ≠ 0 := fun hc => he (move_inj 0 (0:Pt n n n) hn hn hn hx
      (World.origin r) (hc.trans hz.symm))
    simp [pair,he,hy,hz]
  let G := lattice n (0:Plane n n) κ h
  simp only [torusC,torusMoment,dite_eq_right hv,image_singleton]
  change G.covariance (f x) 0 = avg G ((pair x 0).image f) - avg G {f x} * avg G {f 0}
  rw [hm,hz]
  simp only [avg,spinSum,Suscept.pair_eval,Graph.covariance,Graph.mean,Graph.moment]
  simp [monomial]

theorem torusC_of_moments (κ h : ℝ) (x : Cubic)
    (H : ∀ A, Tendsto (torusMoment κ h A) atTop (𝓝 (bulk h (cubicK κ) A))) :
    Tendsto (torusC κ h x) atTop (𝓝 (C h (cubicK κ) x 0)) :=
  ((H (pair x 0)).sub ((H {x}).mul (H {0}))).congr' ((torus_decomp κ h x).mono (fun _ h => h.symm))

theorem torusC_limit (hk : 0 < κ) (hh : 0 < h) (x : Cubic) :
    Tendsto (torusC κ h x) atTop (𝓝 (C h (cubicK κ) x 0)) :=
  torusC_of_moments κ h x (torusMoment_limit hk.le hh)

end FieldParity.Local.Zero
#print axioms FieldParity.Local.Zero.torusMoment_limit
#print axioms FieldParity.Local.Zero.torusC_limit

