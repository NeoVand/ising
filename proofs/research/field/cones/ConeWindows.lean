import ConeProfile

/-! The rare event still to estimate involves many disjoint, explicitly
controlled slabs, each containing a wide three-level section. -/
noncomputable section
open Finset Real
open scoped Classical
namespace ConeMass
variable {V : Type} {H : Chart V (ℤ × ℤ)} {D : Finset V} {S : Finset ℤ}
  {c : ℝ} {l A C k : ℕ} {t : ℤ}

def uncommon (H : Chart V (ℤ × ℤ)) (c : ℝ) (A l k : ℕ) (D : Finset V) :=
  ∃ S : Finset ℤ, k ≤ 128*l*S.card ∧
    Set.PairwiseDisjoint (S:Set ℤ) (window l) ∧
    ∀ t ∈ S, 0 < t-3*l ∧ t+3*l < (k:ℤ) ∧ Admissible H c D A l t ∧
      ¬ thin H (A*(2*l)) D t

theorem admissible_many (hc : 0 < c) (ha : 0 < A) (ha' : 64*C*Ksum c ≤ (A:ℝ))
    (hl : 0 < l) (hs : Set.PairwiseDisjoint (S:Set ℤ) (window l))
    (hd : D.card ≤ C*k) (hk : k ≤ 16*l*S.card) :
    4*(S.filter (fun t => ¬ Admissible H c D A l t)).card ≤ S.card := by
  let T := S.filter (fun t => ¬ Admissible H c D A l t)
  have hT : ∀ t ∈ T, (A:ℝ)*l ≤ charge H c D l t := by
    intro t ht
    exact le_of_not_ge fun h => (mem_filter.mp ht).2 (get_cuts ha h)
  have hz : (T.card:ℝ)*((A:ℝ)*l) ≤ D.card * Ksum c := by
    refine le_trans ?_ (charge_bound (H:=H) hc hs)
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (show T ⊆ S from filter_subset _ _)
      (f:=charge H c D l) (fun i _ _ => charge_nonneg _ _ _ _ i))
    simpa [T] using sum_le_sum hT
  have hk' : 0 ≤ Ksum c := tsum_nonneg fun _ => exp_nonneg _
  have hd' : (D.card:ℝ) ≤ (C:ℝ)*(16*l*S.card) := by
    exact_mod_cast hd.trans (Nat.mul_le_mul_left C hk)
  have h : 4*(T.card:ℝ) ≤ S.card := by
    apply le_of_mul_le_mul_right _ (by positivity : 0 < (A:ℝ)*l)
    calc
      _ = 4*((T.card:ℝ)*((A:ℝ)*l)) := by ring
      _ ≤ 4*(D.card*Ksum c) := by gcongr
      _ ≤ 4*(C*(16*(l:ℝ)*S.card)*Ksum c) := by gcongr
      _ = (64*C*Ksum c)*(l*S.card) := by ring
      _ ≤ (A:ℝ)*(l*S.card) := by gcongr
      _ = _ := by ring
  exact_mod_cast h

def center (l j : ℕ) : ℤ := (8*(l:ℤ)*j + 4*l)
def centers (l k : ℕ) := (range (k/(8*l))).image (center l)

theorem center_sep (hl : 0 < l) {i j : ℕ} (hij : i ≠ j) :
    8*(l:ℤ) ≤ |center l i - center l j| := by
  have h : (1:ℤ) ≤ |(i:ℤ)-j| := by
    rw [le_abs]
    omega
  rw [center,center,add_sub_add_right_eq_sub,←mul_sub,abs_mul,abs_of_nonneg (by positivity : 0 ≤ 8*(l:ℤ))]
  exact le_mul_of_one_le_right (by positivity) h

theorem windows (hl : 0 < l) (hk : 8*l ≤ k) :
    k ≤ 16*l*(centers l k).card ∧ Spaced (centers l k) k ∧
    Set.PairwiseDisjoint (centers l k:Set ℤ) (window l) ∧
    ∀ t ∈ centers l k, 0 < t-3*l ∧ t+3*l < (k:ℤ) := by
  have hs (i) (hi : i ∈ centers l k) (j) (hj : j ∈ centers l k) (hn : i ≠ j) :
      8*(l:ℤ) ≤ |i-j| := by
    obtain ⟨m,_,rfl⟩ := mem_image.mp hi
    obtain ⟨n,_,rfl⟩ := mem_image.mp hj
    exact center_sep hl (fun h => hn (congrArg _ h))
  have hside (t) (ht : t ∈ centers l k) : 0 < t-3*l ∧ t+3*l < (k:ℤ) := by
    obtain ⟨j,hj,rfl⟩ := mem_image.mp ht
    have hn := Nat.mul_le_mul_left (8*l) (mem_range.mp hj)
    have he := hn.trans (Nat.mul_div_le _ _)
    have he' : (8:ℤ)*l*((j:ℤ)+1) ≤ k := by exact_mod_cast he
    unfold center
    rw [mul_add,mul_one] at he'
    have hp : 0 ≤ (8:ℤ)*l*j := by positivity
    omega
  refine ⟨?_,⟨fun i hi => by have := hside i hi; omega,?_⟩,?_,hside⟩
  · have hi : Function.Injective (center l) := by
      intro i j h
      by_contra hn
      have := center_sep hl hn
      rw [h,sub_self,abs_zero] at this
      omega
    rw [centers,card_image_of_injective _ hi,card_range]
    have he := Nat.mod_add_div k (8*l)
    have hx := Nat.mod_lt k (by omega : 0 < 8*l)
    have hp := Nat.mul_le_mul_left (8*l) ((Nat.one_le_div_iff (by omega : 0 < 8*l)).mpr hk)
    rw [Nat.mul_one] at hp
    rw [show 16*l = 8*l+8*l by ring,add_mul]
    omega
  · intro i hi j hj he
    by_contra hn
    have := hs _ hi _ hj hn
    omega
  intro i hi j hj hn
  rw [Function.onFun,disjoint_left]
  intro v hv hw
  simp only [window,mem_Icc] at hv hw
  have := hs _ hi _ hj hn
  rw [le_abs] at this
  omega

theorem select (hc : 0 < c) (ha : 0 < A) (ha' : 64*C*Ksum c ≤ (A:ℝ))
    (hl : 0 < l) (hk : 8*l ≤ k) (hd : D.card ≤ C*k)
    (hf : 32*l*((centers l k).filter (thin H (A*(2*l)) D)).card < k) :
    uncommon H c A l k D := by
  obtain ⟨hk',_,hs,hs'⟩ := windows hl hk
  let S := centers l k
  let T := S.filter (thin H (A*(2*l)) D)
  let U := S.filter fun t => ¬ Admissible H c D A l t
  have he : 4*U.card ≤ S.card := admissible_many hc ha ha' hl hs hd hk'
  have ht : 2*T.card < S.card := by
    apply lt_of_mul_lt_mul_left _ (by positivity : 0 ≤ 16*l)
    exact lt_of_eq_of_lt (by unfold T S; ring) (hf.trans_le hk')
  let W := S \ (T ∪ U)
  have hw : W ⊆ S := sdiff_subset
  refine ⟨W,?_,fun _ hi _ hj => hs (hw hi) (hw hj),?_⟩
  · have h₁ := card_le_card_sdiff_add_card (s:=S) (t:=T ∪ U)
    have h₂ := card_union_le T U
    have h₃ : S.card ≤ 8*W.card := by unfold W; omega
    refine hk'.trans ((Nat.mul_le_mul_left (16*l) h₃).trans_eq ?_)
    ring
  intro t ht
  obtain ⟨hi,hj⟩ := mem_sdiff.mp ht
  exact ⟨(hs' _ hi).1,(hs' _ hi).2,by
    by_contra hn
    exact hj (mem_union_right _ (mem_filter.mpr ⟨hi,hn⟩)),fun h =>
      hj (mem_union_left _ (mem_filter.mpr ⟨hi,h⟩))⟩

end ConeMass
#print axioms ConeMass.admissible_many
#print axioms ConeMass.windows
#print axioms ConeMass.select
