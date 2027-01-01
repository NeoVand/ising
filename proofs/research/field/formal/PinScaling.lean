import PinLattice
import WindBulk
open Finset IsingCover IsingCover.Periodic IsingWind IsingCost IsingTower Filter Topology
open scoped Classical
noncomputable section
namespace HardPin

theorem half_pow (t : ℝ) (n : ℕ) :
    (1/2:ℝ)^⌊t*(n:ℝ)⌋₊ ≤ 2 * scale (Real.log 2 * t) n := by
  let q := ⌊t*(n:ℝ)⌋₊
  have he : (1/2:ℝ)^q = Real.exp (-(q:ℝ) * Real.log 2) := by
    rw [neg_mul,Real.exp_neg,Real.exp_nat_mul,Real.exp_log (by norm_num),one_div,inv_pow]
  rw [he,scale]
  have hl := mul_le_mul_of_nonneg_right (Nat.lt_floor_add_one (t*(n:ℝ))).le
    (Real.log_pos (by norm_num : (1:ℝ)<2)).le
  nth_rw 2 [← Real.exp_log (by norm_num : (0:ℝ)<2)]
  rw [← Real.exp_add,Real.exp_le_exp]
  unfold q
  linarith

theorem depths {v L δ : ℝ} (hv : 0 < v) (hL : 0 < L) (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∃ q : ℕ, q * (L/(n:ℝ)) ≤ δ ∧
      v*(n:ℝ)^3 * (2*(1/2:ℝ)^q) ≤ 1/12 := by
  let t := δ/L
  have ht : 0 < t := by unfold t; positivity
  let b := Real.log 2 * t
  have hb : 0 < b := mul_pos (Real.log_pos (by norm_num)) ht
  filter_upwards [absorb (C:=4*v) (show b/2 < b by linarith) 3,
    (vanishes (half_pos hb)).eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/12)),
    eventually_gt_atTop (0:ℕ)] with n ha hs hn
  refine ⟨⌊t*(n:ℝ)⌋₊,?_,?_⟩
  · apply (mul_le_mul_of_nonneg_right (Nat.floor_le (show 0 ≤ t*(n:ℝ) by positivity))
      (show 0 ≤ L/(n:ℝ) by positivity)).trans
    unfold t
    exact le_of_eq (by field_simp)
  · refine le_trans ?_ (ha.trans hs.le)
    have h := mul_le_mul_of_nonneg_left (half_pow t n)
      (show 0 ≤ 2*v*(n:ℝ)^3 by positivity)
    unfold b
    linarith

variable {A B T J H : Type*} [NormedAddCommGroup A] [AddCommGroup B] [MetricSpace T]
  [AddCommGroup H] {Λ : AddSubgroup A} {D : Deck Λ T H}
  {Γ : ℕ → AddSubgroup B} {d : J → B}
  [∀ n, Fintype (B ⧸ Γ n)] [Fintype J] [∀ n, DecidableEq (B ⧸ Γ n)]
  {M : Mesh D Γ d} {k h p : ℝ} {C : Bulk B} {V : ℝ}

theorem pinned_scaling (hs : Scaling M C V) (hd : Fintype.card J = 3) (dn : ∀ j, d j ≠ 0)
    (hp : Spin.Regime p (Spin.bond k) (Spin.activity k h)) (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ n in atTop, PinMix (Mesh.graphs Γ d (fun _ => k) h n) (M.z n) δ := by
  let L := 1 + ∑ j, |C.ξ (d j)|
  have hL : 0 < L := by unfold L; positivity
  filter_upwards [hs.faithful, hs.norm, hs.count, M.small (D.m/2) (half_pos D.pos),
    depths hs.volume hL hδ, eventually_gt_atTop (0:ℕ)] with n hf hn hv hm hq hp'
  obtain ⟨q,hqt,hqs⟩ := hq
  have nz (j : J) : proj (Γ n) (d j) ≠ 0 := by
    intro hj
    have he : proj (Γ n) (d j) = proj (Γ n) 0 := by rwa [map_zero]
    have hmem := (proj_eq (Γ n)).mp he
    rw [sub_zero] at hmem
    linarith [hf _ hmem (dn j),hm j,D.pos]
  have step (v : B ⧸ Γ n) (j : J) :
      dist (M.z n v) (M.z n (v+proj (Γ n) (d j))) ≤ L / (n:ℝ) := by
    let x := rep (Γ n) v
    have hx : proj (Γ n) x = v := proj_rep _ _
    have he := D.Q.short (M.ι n x) (M.ι n (x+d j))
    rw [← M.cohere,← M.cohere,map_add,hx] at he
    have ht : ‖M.ι n (d j)‖ ≤ L / (n:ℝ) := by
      rw [le_div_iff₀ (by positivity : (0:ℝ)<n),hn]
      have hu := single_le_sum (f:=fun i => |C.ξ (d i)|)
        (fun i _ => abs_nonneg _) (mem_univ j)
      unfold L
      linarith [le_abs_self (C.ξ (d j))]
    exact he.trans (by simpa [map_add] using ht)
  rw [← hv] at hqs
  intro U S far
  exact (periodic (Γ n) d (M.z n) nz hd hp step).pins (by positivity) q hqs U S
    (fun x hx y hy => lt_of_le_of_lt hqt (far x hx y hy))

end HardPin
#print axioms HardPin.half_pow
#print axioms HardPin.depths
#print axioms HardPin.pinned_scaling

