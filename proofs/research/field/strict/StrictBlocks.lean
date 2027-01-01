import StrictProduct

/-! On the face diagonal two distinct shortest channels pay at the final
heat update. By correlation supermultiplicativity this gain repeats. -/
open Finset Spin IsingBand Filter IsingWind.Flat ShapeSymmetry BulkBridge Real
noncomputable section
namespace DiagonalStrict
variable {p u z : ℝ} (hr : Regime p u z)
include hr

theorem lead_positive : 0 < lead p u z :=
  lt_of_le_of_lt (by unfold err; positivity) hr.strict

theorem jump_positive : 0 < jump p u z :=
  mul_pos (by norm_num) (lead_positive hr)

theorem two_channels :
    (2 * (jump p u z)^2) * half u z 0 ≤ half u z (atSite face) := by
  let C := bulkCov cubic u z 0
  let j := jump p u z
  have hj := jump_positive hr
  have hC : ∀ i, 0 ≤ C i :=
    bulk_cov_nonneg cubic hr.interaction.le hr.occupied 0
  let x : Site := (1,0,0)
  let y : Site := (0,1,0)
  let d := atSite face
  have adj {a : Site} (ha : 0 ≠ a) (hm : 0 ∈ cubic.adj a) :
      j * C 0 ≤ C a := by
    apply le_trans _ (bulk_compare cubic hr ha).1
    exact mul_le_mul_of_nonneg_left
      (single_le_sum (f:=C) (fun b _ => hC b) hm) hj.le
  have hx : j * C 0 ≤ C x := adj (by decide) (by decide)
  have hy : j * C 0 ≤ C y := adj (by decide) (by decide)
  have hxy : ({x,y} : Finset Site) ⊆ cubic.adj d := by decide
  have he : 2*j*C 0 ≤ ∑ i ∈ cubic.adj d, C i := by
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (f:=C) hxy (fun i _ _ => hC i))
    rw [sum_pair (by decide : x ≠ y)]
    linarith
  have hd : j * (∑ i ∈ cubic.adj d, C i) ≤ C d :=
    (bulk_compare cubic hr (by decide : (0:Site) ≠ d)).1
  change 2*j^2*(2*C 0) ≤ 2*C d
  linarith only [hd,mul_le_mul_of_nonneg_left he (show 0 ≤ j from hj.le)]

theorem repeat_gain (v : Cubic) {b : ℝ} (hb : 0 < b)
    (hh : b * half u z 0 ≤ half u z (atSite v)) (n : ℕ) :
    b^n * half u z 0 ≤ half u z (atSite (n • v)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    apply le_of_mul_le_mul_right _ (diag hr)
    rw [succ_nsmul,map_add]
    refine le_trans ?_ (glue hr _ _)
    convert mul_le_mul ih hh (mul_nonneg hb.le (diag hr).le) (positive hr _).le using 1
    ring

theorem rate_gain (v : Cubic) {b : ℝ} (hb : 0 < b)
    (hh : b * half u z 0 ≤ half u z (atSite v)) :
    (physical hr).ξ v ≤ -log b := by
  apply le_of_tendsto (norm_limit hr v)
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  have hs := log_le_log (pow_pos hb n)
    ((le_div_iff₀ (diag hr)).mpr (repeat_gain hr v hb hh n))
  rw [log_pow] at hs
  exact (div_le_iff₀ (by exact_mod_cast hn : (0:ℝ)<n)).mpr (by linarith)

theorem face_short :
    (physical hr).ξ face ≤ -log (2 * jump p u z ^ 2) :=
  rate_gain hr _ (by have := jump_positive hr; positivity) (two_channels hr)

theorem tail (r : Site → ℕ) (h0 : r 0 = 0)
    (hs : ∀ i j, j ∈ cubic.adj i → r i ≤ r j + 1)
    (k : ℕ) (i : Site) (hi : k ≤ r i) :
    bulkCov cubic u z 0 i ≤ (6*δ p u z)^k * bulkCov cubic u z 0 0 := by
  have hd := (budget hr).1
  induction k generalizing i with
  | zero => simpa using bulk_cov_le_diag cubic hr.interaction.le hr.occupied 0 i
  | succ k ih =>
    let M := (6*δ p u z)^k * bulkCov cubic u z 0 0
    have hm : 0 ≤ M := mul_nonneg (by positivity)
      (bulk_cov_pos cubic hr.interaction.le hr.occupied _).le
    have hb : (∑ j ∈ cubic.adj i, bulkCov cubic u z 0 j) ≤ (6:ℝ)*M := by
      refine (sum_le_sum (g := fun _ => M) fun j h => ih j (by have := hs i j h; omega)).trans ?_
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast cubic.degree i) hm
    refine (bulk_compare cubic hr (o := 0) (i := i) (by rintro rfl; omega)).2.trans ?_
    rw [pow_succ]
    unfold M at *
    linarith only [mul_le_mul_of_nonneg_left hb hd.le]

theorem bound_all (v : Cubic) :
    length₁ v * -log (6*δ p u z) ≤ (physical hr).ξ v := by
  have h (i j : Site) (hj : j ∈ cubic.adj i) : len i ≤ len j + 1 := by
    obtain ⟨a,ha,rfl⟩ := mem_map.mp hj
    change len i ≤ len (i+a) + 1
    simp only [steps3,mem_insert,mem_singleton] at ha
    rcases ha with rfl|rfl|rfl|rfl|rfl|rfl <;> simp [len] <;> omega
  apply ge_of_tendsto (norm_limit hr v)
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  let x := atSite (n • v)
  have hd := (budget hr).1
  have hh : half u z x ≤ (6*δ p u z)^len x * half u z 0 := by
    unfold half
    linarith only [tail hr len rfl h (len x) x le_rfl]
  have hu := log_le_log (div_pos (positive hr _) (diag hr)) ((div_le_iff₀ (diag hr)).mpr hh)
  have he : len x = n * length₁ v := length_smul v n
  rw [log_pow,he,Nat.cast_mul] at hu
  exact (le_div_iff₀ (by exact_mod_cast hn : (0:ℝ)<n)).mpr (by unfold x at hu; linarith)

theorem face_long : (physical hr).ξ e₁ < (physical hr).ξ face := by
  have he : length₁ e₁ = 1 := rfl
  have hf : length₁ face = 2 := rfl
  have hd := (budget hr).1
  have h' := (budget hr).2.1
  have hq : (6*δ p u z)^2 < lead p u z/2 := by nlinarith
  have hh := log_lt_log (by positivity) hq
  rw [log_pow] at hh
  have hu := (comparison hr e₁).2
  have hl := bound_all hr face
  rw [he] at hu
  rw [hf] at hl
  push_cast at *
  linarith

end DiagonalStrict
#print axioms DiagonalStrict.two_channels
#print axioms DiagonalStrict.repeat_gain
#print axioms DiagonalStrict.rate_gain
#print axioms DiagonalStrict.face_short
#print axioms DiagonalStrict.tail
#print axioms DiagonalStrict.bound_all
#print axioms DiagonalStrict.face_long
