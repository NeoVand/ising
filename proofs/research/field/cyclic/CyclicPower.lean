import CyclicSpectrum

/-! A cone bound and bounded open endpoint weights force a
subprobability law. Only finitely many heights are tested at once. -/
noncomputable section
namespace IsingCyclic
open Finset WindingBand IsingBand Real Filter Topology
open scoped Classical

variable {p : Pole.Law} {B : ℕ}

def aug : Pole.Layer →ₐ[ℝ] ℝ :=
  AddMonoidAlgebra.lift ℝ ℝ Offset 1

theorem aug_eq (c : Pole.Layer) : aug c = ∑ u ∈ c.coeff.support, c.coeff u := by
  simp [aug,AddMonoidAlgebra.lift_apply',Finsupp.sum]

theorem triangle (f g : ℕ → ℝ) (hf : ∀ i, 0 ≤ f i) (hg : ∀ i, 0 ≤ g i)
    (N M : ℕ) :
    (∑ j ∈ range (N+1), f j) * (∑ k ∈ range (M+1), g k) ≤
      ∑ t ∈ range (N+M+1), ∑ j ∈ range (t+1), f j * g (t-j) := by
  let q : ℕ × ℕ → (Σ _ : ℕ, ℕ) := fun z => ⟨z.1+z.2,z.1⟩
  let S := range (N+1) ×ˢ range (M+1)
  let T : Finset (Σ _ : ℕ, ℕ) := (range (N+M+1)).sigma (fun t => range (t+1))
  have hi : Set.InjOn q S := by
    rintro ⟨i,j⟩ _ ⟨u,v⟩ _ h
    simp [q] at h
    ext <;> simp <;> omega
  have hs : S.image q ⊆ T := by
    intro z hz
    obtain ⟨⟨j,k⟩,hk,rfl⟩ := mem_image.mp hz
    simp [S] at hk
    simp [T,q];omega
  have he := sum_le_sum_of_subset_of_nonneg (f := fun z => f z.2 * g (z.1-z.2)) hs
    (fun z _ _ => mul_nonneg (hf _) (hg _))
  rw [sum_image hi] at he
  rw [sum_mul_sum]
  simpa only [S,T,q,sum_product,sum_sigma,Nat.add_sub_cancel_left] using he

theorem grow (hp : Pole.Positive p) (N b : ℕ) :
    (∑ j ∈ range (N+1), aug (p j))^b ≤
    ∑ t ∈ range (N*b+1), aug (Pole.blocks p b t) := by
  have hf j : 0 ≤ aug (p j) := by
    rw [aug_eq]
    exact sum_nonneg fun u _ => hp.nonneg _ _
  induction b with
  | zero => simp [Pole.blocks]
  | succ b ih =>
    have hg t : 0 ≤ aug (Pole.blocks p b t) := by
      rw [aug_eq]
      exact sum_nonneg fun u _ => hp.positive_block _ _ _
    rw [pow_succ',Nat.mul_succ,Nat.add_comm (N*b)]
    apply (mul_le_mul_of_nonneg_left ih (sum_nonneg (fun j _ => hf j))).trans
    apply (triangle _ _ hf hg N (N*b)).trans
    exact le_of_eq (by simp [Pole.blocks,map_sum,map_mul])

theorem no_growth {y C : ℝ} (h : ∀ b : ℕ, 1 ≤ (b:ℝ) → y^b ≤ C*b^3) :
    y ≤ 1 := by
  by_contra! hy
  have h' : 0 < y := by linarith
  have ht := (tendsto_pow_const_mul_const_pow_of_lt_one 3
    (inv_nonneg.mpr h'.le) (inv_lt_one_of_one_lt₀ hy)).const_mul C
  rw [mul_zero] at ht
  obtain ⟨b,hb,hk⟩ := ((eventually_ge_atTop (1:ℕ)).and
    (ht.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1)))).exists
  have hu := h b (by exact_mod_cast hb)
  change C * ((b:ℝ)^3 * (y⁻¹)^b) < 1 at hk
  rw [← mul_assoc,inv_pow,← div_eq_mul_inv,div_lt_one (pow_pos h' _)] at hk
  exact (not_lt.mpr hu) hk

end IsingCyclic
#print axioms IsingCyclic.aug_eq
#print axioms IsingCyclic.triangle
#print axioms IsingCyclic.grow
#print axioms IsingCyclic.no_growth

