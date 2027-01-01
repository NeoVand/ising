import StrictMessage
import StrictScalar

/-! Propagation of a one-sided perturbation in the deletion recursion. -/
open Finset Spin
noncomputable section
namespace DiagonalStrict
variable {T : Type} [DecidableEq T] (G : Net T) {u z D : ℝ}
  {f : T → ℝ} {s t : Finset T} {i : T}
  (hu : 0 < u) (hf : ∀ i, 0 < f i)

include hu hf

theorem msg_small (hz : 0 < z) (ht : z*u*(1+u)^12 ≤ 1/100)
    (hb : ∀ j ∈ s, f j ≤ z*(1+u)^6) (i : T) :
    1 + u * msg G u f s i ≤ 101/100 := by
  by_cases hi : i ∈ s
  · rw [msg_rec G hu.le hf hi]
    let a := f i * ratio G u f (s.erase i) (G.adj i)
    have ha : 0 < a := mul_pos (hf i) (ratio_pos G hu.le hf _ _)
    have hb' : a / (1+a) ≤ z*(1+u)^6 * (1+u)^6 := by
      refine (div_le_self ha.le (by linarith : 1 ≤ 1+a)).trans ?_
      exact mul_le_mul (hb i hi)
        ((ratio_le G hu.le hf _ _).trans
          (pow_le_pow_right₀ (by linarith) (G.degree i)))
        (ratio_pos G hu.le hf _ _).le (by positivity)
    change 1 + u*(a/(1+a)) ≤ _
    linarith only [ht,mul_le_mul_of_nonneg_left hb' hu.le]
  · rw [absent G hi]
    norm_num

theorem ratio_osc (hD : 0 ≤ D) (B : Finset T)
    (hb : ∀ C ⊆ B, ∀ j ∈ B, 1 + u * msg G u (boost u f C) s j ≤ 101/100 ∧
      1 + u * msg G u (boost u f C) t j ≤ 101/100 ∧
      msg G u (boost u f C) s j - msg G u (boost u f C) t j ≤ D) :
    ratio G u f t B ≤ (101/100)^B.card ∧
    ratio G u f s B - ratio G u f t B ≤ B.card * (101/100)^B.card * u * D := by
  induction B using Finset.induction_on with
  | empty =>
    have he : boost u f ∅ = f := by ext; simp [boost]
    simp [ratio,he,(Z_pos G hu.le hf t).ne',(Z_pos G hu.le hf s).ne']
  | @insert j B hj ih =>
    have hB := subset_insert j B
    obtain ⟨hr,hd⟩ := ih (fun C hC a ha => hb C (hC.trans hB) a (hB ha))
    obtain ⟨hs,ht,hm⟩ := hb B hB j (mem_insert_self j B)
    have hn (x : Finset T) :
        0 ≤ 1 + u * msg G u (boost u f B) x j :=
      add_nonneg zero_le_one (mul_nonneg hu.le
        (msg_bounds G hu.le (boost_pos hu.le hf B) x j).1)
    rw [ratio_add G hu.le hf _ hj,ratio_add G hu.le hf _ hj,
      card_insert_of_notMem hj,pow_succ,Nat.cast_add,Nat.cast_one]
    refine ⟨by rw [mul_comm]; exact mul_le_mul hr ht (hn t) (by positivity),?_⟩
    have hx : (1+u*msg G u (boost u f B) s j) *
        (ratio G u f s B-ratio G u f t B) ≤ 101/100 * (B.card * (101/100)^B.card * u * D) :=
      mul_le_mul_of_nonneg_left hd (hn s) |>.trans
        (mul_le_mul_of_nonneg_right hs (by positivity))
    have hy := (mul_le_mul_of_nonneg_left hm (ratio_pos G hu.le hf t B).le).trans
      (mul_le_mul_of_nonneg_right hr hD)
    linarith only [hx,mul_le_mul_of_nonneg_left hy hu.le,
      show 0 ≤ (101/100)^B.card * u * D by positivity]

theorem msg_osc (hi : i ∈ s) (hi' : i ∈ t) (hD : 0 ≤ D)
    (hb : ∀ C ⊆ G.adj i, ∀ j ∈ G.adj i,
      1 + u * msg G u (boost u f C) (s.erase i) j ≤ 101/100 ∧
      1 + u * msg G u (boost u f C) (t.erase i) j ≤ 101/100 ∧
      msg G u (boost u f C) (s.erase i) j - msg G u (boost u f C) (t.erase i) j ≤ D) :
    msg G u f s i - msg G u f t i ≤ f i * 7*u*D := by
  have hh := (ratio_osc G hu hf hD (G.adj i) hb).2
  have hg : (#(G.adj i):ℝ) * (101/100)^#(G.adj i) ≤ 7 := by
    refine (mul_le_mul (show (#(G.adj i):ℝ) ≤ 6 by exact_mod_cast G.degree i)
      (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 101/100) (G.degree i))
      (by positivity) (by norm_num)).trans ?_
    norm_num
  have hl := hh.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hg hu.le) hD)
  let a := f i * ratio G u f (s.erase i) (G.adj i)
  let b := f i * ratio G u f (t.erase i) (G.adj i)
  have ha : 0 < a := mul_pos (hf i) (ratio_pos G hu.le hf _ _)
  have ht : 0 < b := mul_pos (hf i) (ratio_pos G hu.le hf _ _)
  rw [msg_rec G hu.le hf hi,msg_rec G hu.le hf hi']
  change a/(1+a) - b/(1+b) ≤ _
  rw [div_sub_div _ _ (by positivity) (by positivity),div_le_iff₀ (by positivity)]
  refine le_trans (b := f i * 7*u*D) ?_ (le_mul_of_one_le_right
    (mul_nonneg (mul_nonneg (mul_nonneg (hf i).le (by norm_num)) hu.le) hD)
    (one_le_mul_of_one_le_of_one_le (by linarith) (by linarith)))
  have h : a-b ≤ f i * 7*u*D := by
    unfold a b
    linarith only [mul_le_mul_of_nonneg_left hl (hf i).le]
  linarith only [h]

end DiagonalStrict
#print axioms DiagonalStrict.msg_small
#print axioms DiagonalStrict.ratio_osc
#print axioms DiagonalStrict.msg_osc
