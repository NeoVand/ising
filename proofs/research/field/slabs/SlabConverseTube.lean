import SlabConverseHeight
import SlabConverseAxis

/-! Exponential decay in the long-cylinder limit, allowing different lengths at each section. -/
noncomputable section
namespace FieldParity.Local.Zero
open Finset IsingCover Real Filter Topology IsingWind.Flat TilePressure
open FieldGlue.Box
open scoped Classical Fin.CommRing
variable {κ c : ℝ}

def along (κ : ℝ) (d n t : ℕ) :=
  avg (lattice (t+1) (0:Plane (n+1) (n+1)) κ 0)
    (pair 0 (torusMove 0 (0:Pt (t+1) (n+1) (n+1)) (d • axis 0)))

def Tubes (κ c : ℝ) :=
  ∀ d : ℕ, ∀ᶠ n in atTop, ∀ ε : ℝ, 0 < ε → ∀ᶠ t in atTop,
    along κ d n t ≤ exp (1 - c*d) + ε

theorem axis_radius (d : ℕ) : radius (d • axis 0) = d := by
  rw [dilate_radius]
  norm_num [axis, radius]

theorem periodic_pair (hk : 0 ≤ κ) (hc : 0 < c) (d n t : ℕ)
    (hn : 2*(d+1) < n+1) (ht : 2*(d+1) < t+1)
    (H : Control (lattice (t+1) (0:Plane (n+1) (n+1)) κ 0) c) :
    along κ d n t ≤ exp (1 - c*d) := by
  let o : Pt (t+1) (n+1) (n+1) := 0
  let w : Plane (n+1) (n+1) := 0
  let P := periodic κ w (show 2 < t+1 by omega) (show 2 < n+1 by omega)
    (show 2 < n+1 by omega)
  have hclear : P.clear (d+1) := periodic_clear κ w ht hn hn (by omega) (by omega) (by omega)
  have hm := P.radial_height hclear (o:=o) (y:=torusMove w o (d • axis 0)) (x:=d • axis 0)
    ((cube_mem _ _).mpr (by rw [axis_radius]; omega)) rfl
  rw [axis_radius,Int.toNat_natCast] at hm
  exact (H.direct (fun _ => hk) (fun _ => rfl) hm).trans (exp_le_exp.mpr (by linarith))

theorem Tubes.bulk_bound (H : Tubes κ c) (hk : 0 ≤ κ) (d : ℕ) :
    two κ 0 (d • axis 0) ≤ exp (1 - c*d) := by
  apply le_of_tendsto ((limit 0 (cubicK κ) le_rfl (cubic_pos hk) (pair (d • axis 0) 0)).comp
    cube_exhausts)
  filter_upwards [eventually_ge_atTop d] with R hR
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨n,hn,hf⟩ := ((eventually_gt_atTop (2*(R+1))).and (H d)).exists
  obtain ⟨t,ht,hu⟩ := ((eventually_gt_atTop (2*(R+1))).and (hf ε hε)).exists
  exact (periodic_dominates hk (show 2*(R+1) < t+1 by omega)
    (show 2*(R+1) < n+1 by omega) (show 2*(R+1) < n+1 by omega) 0 0
    (x:=d • axis 0) ((cube_mem R _).mpr (by rw [axis_radius]; omega))).trans hu


theorem Tubes.rate (H : Tubes κ c) (hk : 0 < κ) :
    c ≤ lengthRate hk (le_refl 0) (axis 0) := by
  have h0 : Tendsto (fun n : ℕ => 1 / (n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have ht : Tendsto (fun n : ℕ => c - 1 / (n:ℝ)) atTop (𝓝 c) := by
    simpa using h0.const_sub c
  apply le_of_tendsto_of_tendsto ht (inverse_length hk le_rfl _)
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  have hb : C 0 (cubicK κ) (n • axis 0) 0 ≤ exp (1 - c*n) := by
    rw [C,singleton_vanishes hk.le,zero_mul,sub_zero]
    exact H.bulk_bound hk.le n
  have hl := log_le_log ((physicalCorrelation hk le_rfl).pos (n • axis 0)) hb
  change log (C 0 (cubicK κ) (n • axis 0) 0) ≤ _ at hl
  rw [log_exp] at hl
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  rw [le_div_iff₀ hp, sub_mul, div_mul_cancel₀ _ hp.ne']
  linarith

theorem finite_iff_tubes (hk : 0 < κ) :
    Summable (two κ 0) ↔ ∃ c > 0, Tubes κ c := by
  constructor
  · intro hs
    obtain ⟨r,c,C⟩ := (finite_iff hk.le).mp hs
    refine ⟨c,C.pos,?_⟩
    intro d
    filter_upwards [eventually_gt_atTop (2*(d+r+2))] with n hn
    intro ε hε
    filter_upwards [eventually_gt_atTop (2*(d+r+2))] with t ht
    exact (periodic_pair hk.le C.pos d n t (by omega) (by omega)
      (C.periodic_control hk.le le_rfl (by omega) (by omega) (by omega) _)).trans
        (le_add_of_nonneg_right hε.le)
  rintro ⟨c,hc,H⟩
  exact (finite_iff_axial hk).mpr (hc.trans_le (H.rate hk))

end FieldParity.Local.Zero
#print axioms FieldParity.Local.Zero.periodic_pair
#print axioms FieldParity.Local.Zero.Tubes.rate
#print axioms FieldParity.Local.Zero.finite_iff_tubes

