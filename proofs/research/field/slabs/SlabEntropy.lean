import SlabRecord

/-! Slab estimates for the physical cubic lattice. -/
noncomputable section
namespace FieldParity.Local.Slabs
open IsingCover Finset Real Filter Topology IsingWind.Flat TilePressure
open scoped Classical
variable {κ h : ℝ}

/- The code is charged one small exponential factor for its *total*
length. There is no logarithm of the block length in the prefactor. -/
variable {J D B : Type} [Fintype D] [Fintype B]

def costCode (δ : ℝ) (x : D → ℤ) := ∏ i, ConeMass.kernel δ (x i)

theorem budget (F : Finset (D → ℤ)) {δ : ℝ} (hd : 0 < δ) :
    (∑ x ∈ F, costCode δ x) ≤ ConeMass.Ksum δ ^ Fintype.card D := by
  let S := fun i : D => F.image (fun x => x i)
  have he : F ⊆ Fintype.piFinset S :=
    fun x hx => Fintype.mem_piFinset.mpr (fun i => mem_image_of_mem (fun q => q i) hx)
  apply (sum_le_sum_of_subset_of_nonneg he
    (f:=costCode δ) (fun _ _ _ => prod_nonneg (fun _ _ => (exp_pos _).le))).trans
  unfold costCode
  rw [←prod_univ_sum (κ:=fun _ : D => ℤ) S (fun _ => ConeMass.kernel δ),
    ←card_univ,←prod_const]
  exact prod_le_prod₀ (fun _ _ => sum_nonneg fun _ _ => (exp_pos _).le)
    (fun i _ => (ConeMass.summable hd).sum_le_tsum (S i) (fun _ _ => (exp_pos _).le))

theorem encode (J₀ : Finset J) (label : J → B) (code : J → D → ℤ)
    (hi : Set.InjOn (fun j => (label j,code j)) J₀) {δ : ℝ} (hd : 0 < δ) :
    (∑ j ∈ J₀, costCode δ (code j)) ≤
      Fintype.card B * ConeMass.Ksum δ ^ Fintype.card D := by
  apply le_trans (fiber_sum J₀ label (fun j => costCode δ (code j))
    (fun _ => ConeMass.Ksum δ ^ Fintype.card D) ?_)
  · rw [sum_const,nsmul_eq_mul]
    have h : 0 ≤ ConeMass.Ksum δ := tsum_nonneg (fun _ => (exp_pos _).le)
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_univ _)) (by positivity)
  intro i _
  have h : Set.InjOn code ((J₀.filter fun j => label j = i) : Set J) := by
    intro a ha b hb eq
    obtain ⟨ha,ea⟩ := mem_filter.mp ha
    obtain ⟨hb,eb⟩ := mem_filter.mp hb
    exact hi ha hb (Prod.ext (ea.trans eb.symm) eq)
  rw [←sum_image h]
  exact budget _ hd

theorem record_count (J₀ : Finset J) (label : J → B) (code : J → D → ℤ)
    (hi : Set.InjOn (fun j => (label j,code j)) J₀) {δ n : ℝ} (hd : 0 < δ)
    (hs : ∀ j ∈ J₀, (∑ i, |(code j i:ℝ)|) ≤ n) :
    (J₀.card:ℝ) ≤ exp (δ*n) * (Fintype.card B * ConeMass.Ksum δ ^ Fintype.card D) := by
  rw [←div_le_iff₀' (exp_pos _),div_eq_mul_inv,←exp_neg,←nsmul_eq_mul,←sum_const]
  apply le_trans _ (encode J₀ label code hi hd)
  apply sum_le_sum
  intro j hj
  unfold costCode ConeMass.kernel
  rw [←exp_sum,←mul_sum,neg_mul,exp_le_exp]
  exact neg_le_neg (mul_le_mul_of_nonneg_left (hs j hj) hd.le)

end FieldParity.Local.Slabs
#print axioms FieldParity.Local.Slabs.encode
#print axioms FieldParity.Local.Slabs.record_count
