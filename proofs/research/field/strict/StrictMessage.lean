import StrictBlocks

/-! A site-dependent deletion recursion for the down-spin gas.
A vertex outside the box has occupation probability zero. -/
open Spin Finset
noncomputable section
namespace DiagonalStrict
variable {T : Type} [DecidableEq T] (G : Net T) {u z : ℝ} {f : T → ℝ}

def weight (u : ℝ) (f : T → ℝ) (A : Finset T) :=
  (∏ i ∈ A, f i) * (1+u)^edges G A
def Z (u : ℝ) (f : T → ℝ) (s : Finset T) :=
  ∑ A ∈ s.powerset, weight G u f A
def msg (u : ℝ) (f : T → ℝ) (s : Finset T) (i : T) :=
  mean s (weight G u f) (single i)
def boost (u : ℝ) (f : T → ℝ) (B : Finset T) (j : T) :=
  f j * (if j ∈ B then 1+u else 1)
def ratio (u : ℝ) (f : T → ℝ) (s B : Finset T) :=
  Z G u (boost u f B) s / Z G u f s

theorem boosted (B A : Finset T) :
    weight G u (boost u f B) A = (1+u)^#(B ∩ A) * weight G u f A := by
  simp only [weight,boost,prod_mul_distrib,← prod_filter,filter_mem_eq_inter,prod_const]
  rw [inter_comm]
  ring

theorem absent {s : Finset T} {i : T} (hi : i ∉ s) :
    msg G u f s i = 0 := by
  have ha : raw s (weight G u f) (single i) = 0 := by
    exact sum_eq_zero fun A h => by
      have hn : i ∉ A := fun q => hi (mem_powerset.mp h q)
      simp [single,hit,hn]
  rw [msg,mean,ha,zero_div]

omit [DecidableEq T] in
theorem raw_vacant (s : Finset T) [DecidableEq T] (W g : Fn T) (i : T) :
    raw (s.erase i) W g = raw s W g - raw s W (single i * g) := by
  have ht : (s.erase i).powerset = s.powerset.filter (fun A => i ∉ A) := by
    ext A
    simp [subset_erase]
  rw [raw,ht,sum_filter,raw,raw,← sum_sub_distrib]
  exact sum_congr rfl fun A _ => by by_cases h : i ∈ A <;> simp [h,single,hit]

variable (hu : 0 ≤ u) (hf : ∀ i, 0 < f i)
include hu hf

theorem weight_pos (A : Finset T) : 0 < weight G u f A :=
  mul_pos (prod_pos fun i _ => hf i) (by positivity)
theorem Z_pos (s : Finset T) : 0 < Z G u f s :=
  sum_pos (fun _ _ => weight_pos G hu hf _) ⟨∅,mem_powerset.mpr (empty_subset _)⟩
theorem boost_pos (B : Finset T) : ∀ i, 0 < boost u f B i := by
  intro i
  exact mul_pos (hf i) (by split <;> positivity)
theorem ratio_pos (s B : Finset T) : 0 < ratio G u f s B :=
  div_pos (Z_pos G hu (boost_pos hu hf B) s) (Z_pos G hu hf s)
theorem ratio_le (s B : Finset T) : ratio G u f s B ≤ (1+u)^B.card := by
  rw [ratio,div_le_iff₀ (Z_pos G hu hf s),Z,Z,mul_sum]
  apply sum_le_sum
  intro A _
  rw [boosted]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by linarith) (card_le_card inter_subset_left))
    (weight_pos G hu hf A).le

theorem msg_vacant (s : Finset T) (i : T) :
    1 - msg G u f s i = Z G u f (s.erase i) / Z G u f s := by
  have hv := raw_vacant s (weight G u f) 1 i
  rw [mul_one] at hv
  have he (t : Finset T) : raw t (weight G u f) 1 = Z G u f t := by simp [raw,Z]
  rw [he,he] at hv
  change 1 - _ / Z G u f s = _
  rw [hv,sub_div,div_self (Z_pos G hu hf s).ne']

theorem msg_bounds (s : Finset T) (i : T) :
    0 ≤ msg G u f s i ∧ msg G u f s i ≤ 1 := by
  refine ⟨div_nonneg (sum_nonneg fun A _ => mul_nonneg (weight_pos G hu hf A).le
    (by unfold single hit; split <;> norm_num)) (Z_pos G hu hf s).le,?_⟩
  rw [← sub_nonneg,msg_vacant G hu hf]
  exact div_nonneg (Z_pos G hu hf _).le (Z_pos G hu hf _).le

theorem msg_rec {s : Finset T} {i : T} (hi : i ∈ s) :
    let a := f i * ratio G u f (s.erase i) (G.adj i)
    msg G u f s i = a / (1+a) := by
  have he : raw s (weight G u f) (single i) =
      f i * Z G u (boost u f (G.adj i)) (s.erase i) := by
    rw [raw,← sum_filter_add_sum_filter_not _ (fun A => i ∈ A)]
    rw [sum_eq_zero (s := s.powerset.filter (fun A => i ∉ A)) (fun A hA => by
      simp [single,hit,(mem_filter.mp hA).2]),add_zero,Z,mul_sum]
    symm
    refine sum_bij' (fun A _ => insert i A) (fun A _ => A.erase i) ?_ ?_ ?_ ?_ ?_
    · intro A hA
      exact mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hi
        ((mem_powerset.mp hA).trans (erase_subset _ _))),mem_insert_self _ _⟩
    · exact fun A hA => mem_powerset.mpr (erase_subset_erase _ (mem_powerset.mp
        (mem_filter.mp hA).1))
    · exact fun A hA => erase_insert (fun hi' => notMem_erase _ _ (mem_powerset.mp hA hi'))
    · exact fun A hA => insert_erase (mem_filter.mp hA).2
    · intro A hA
      have hn : i ∉ A := fun hi' => notMem_erase _ _ (mem_powerset.mp hA hi')
      rw [boosted]
      simp [weight,single,hit,edges_add G _ _ hn,prod_insert hn,pow_add]
      ring
  have h : msg G u f s i = (f i * ratio G u f (s.erase i) (G.adj i)) *
      (1 - msg G u f s i) := by
    rw [msg_vacant G hu hf,ratio,msg,mean,he]
    change _ / Z G u f s = _
    have := Z_pos G hu hf (s.erase i)
    field_simp
  dsimp only
  rw [eq_div_iff (show (0:ℝ) < 1 + _ from add_pos zero_lt_one
    (mul_pos (hf i) (ratio_pos G hu hf _ _))).ne']
  linarith only [h]

theorem ratio_add (s : Finset T) {B : Finset T} {i : T} (hi : i ∉ B) :
    ratio G u f s (insert i B) =
      (1 + u * msg G u (boost u f B) s i) * ratio G u f s B := by
  let g := boost u f B
  have he : Z G u (boost u f (insert i B)) s =
      Z G u g s + u * raw s (weight G u g) (single i) := by
    rw [Z,Z,raw,mul_sum,← sum_add_distrib]
    refine sum_congr rfl fun A _ => ?_
    unfold g
    rw [boosted,boosted]
    by_cases h : i ∈ A
    · rw [insert_inter_of_mem h,card_insert_of_notMem (by simp [hi]),pow_succ]
      simp [single,hit,h]
      ring
    · rw [insert_inter_of_notMem h]
      simp [single,hit,h]
  have := Z_pos G hu (boost_pos hu hf B) s
  rw [ratio,he]
  change _ = (1+u * (_ / Z G u g s)) * (Z G u g s / Z G u f s)
  unfold g
  field_simp

end DiagonalStrict
#print axioms DiagonalStrict.msg_bounds
#print axioms DiagonalStrict.msg_rec
#print axioms DiagonalStrict.ratio_add
