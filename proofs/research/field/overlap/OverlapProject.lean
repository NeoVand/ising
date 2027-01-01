import OverlapRate

/-! From an arbitrary complete sector expansion to positive spectral
weights, grouping degenerate energies before taking norms. -/
noncomputable section
open Finset IsingBand Real
open scoped Classical
namespace SpinOverlap

variable {U : Type} [NormedAddCommGroup U] [InnerProductSpace ℂ U]
    {T : U →ₗ[ℂ] U} {u v : U} {a b : ℝ}
theorem orth (ht : T.IsSymmetric) (hu : T u = (a:ℂ) • u) (hv : T v = (b:ℂ) • v)
    (h : a ≠ b) : inner ℂ u v = 0 := by
  have hh := ht u v
  rw [hu,hv,inner_smul_left,inner_smul_right,Complex.conj_ofReal] at hh
  exact (mul_eq_zero.mp ((sub_mul (a:ℂ) (b:ℂ) (inner ℂ u v)).trans
    (sub_eq_zero.mpr hh))).resolve_left (sub_ne_zero.mpr (by exact_mod_cast h))

variable {ι : Type} (s : Finset ι) (val : ι → ℝ) (z : ι → U)

def block (a : ℝ) : U := ∑ i ∈ s with val i = a, z i

omit [InnerProductSpace ℂ U] in
theorem total :
    (∑ a ∈ s.image val, block s val z a) = ∑ i ∈ s, z i := by
  exact sum_fiberwise_of_maps_to (fun i hi => mem_image_of_mem val hi) _

theorem eigen (hz : ∀ i ∈ s, T (z i) = (val i:ℂ) • z i) (a : ℝ) :
    T (block s val z a) = (a:ℂ) • block s val z a := by
  rw [block,map_sum,smul_sum]
  exact sum_congr rfl fun i hi => by
    obtain ⟨h₁,h₂⟩ := mem_filter.mp hi
    rw [hz i h₁,h₂]

theorem moments (ht : T.IsSymmetric) (hz : ∀ i ∈ s, T (z i) = (val i:ℂ) • z i)
    (hu : u = ∑ i ∈ s, z i) (t : ℕ) :
    inner ℂ u ((T^t) u) = ((∑ a ∈ s.image val, ‖block s val z a‖^2 * a^t : ℝ):ℂ) := by
  have pow (a : ℝ) : (T^t) (block s val z a) = (a:ℂ)^t • block s val z a := by
    induction t with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', Module.End.mul_apply, ih, map_smul, eigen s val z hz, smul_smul,
        pow_succ]
  rw [hu, ←total s val z, map_sum, inner_sum, Complex.ofReal_sum]
  refine sum_congr rfl fun a ha => ?_
  rw [pow a, inner_smul_right, sum_inner, sum_eq_single_of_mem a ha]
  · rw [inner_self_eq_norm_sq_to_K,Complex.ofReal_mul,Complex.ofReal_pow,
        Complex.ofReal_pow,mul_comm]
    rfl
  · intro y _ hy
    exact orth ht (eigen s val z hz y) (eigen s val z hz a) hy

variable {e g C : ℝ} {H : Finset ℝ} {f : ℕ → ℝ} {r : ℝ → ℝ}

theorem remainder (hr : ∀ a, 0 ≤ r a) (hh : e ∈ H) (h₀ : ∀ a ∈ H, 0 ≤ a)
    (hgap : ∀ a ∈ H, a ≠ e → a ≤ exp (-g))
    (hm : ∀ t, f t = ∑ a ∈ H, r a * a^t) (hC : f 0 ≤ C) :
    0 ≤ r e ∧ r e ≤ f 0 ∧ |f 0| ≤ C ∧
    ∀ t, |f t-r e*e^t| ≤ C * rate g t := by
  have at0 : f 0 = ∑ a ∈ H, r a := by simpa using hm 0
  have fp : 0 ≤ f 0 := at0.symm ▸ (sum_nonneg fun a _ => hr a : (0:ℝ) ≤ ∑ a ∈ H, r a)
  refine ⟨hr _,at0.symm ▸ single_le_sum (fun a _ => hr a) hh,
    (abs_of_nonneg fp).le.trans hC,?_⟩
  intro t
  have er : (∑ a ∈ H.erase e, r a) ≤ C :=
    (sum_le_sum_of_subset_of_nonneg (erase_subset _ _) (fun a _ _ => hr a)).trans
      (at0.symm.le.trans hC)
  rw [hm,←sum_erase_eq_sub hh,abs_of_nonneg]
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right er (rate_pos g t).le)
    rw [sum_mul]
    refine sum_le_sum fun a ha => ?_
    obtain ⟨hne,hmem⟩ := mem_erase.mp ha
    rw [← WindingBand.rate_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (h₀ _ hmem) (hgap _ hmem hne) _) (hr _)
  · exact sum_nonneg fun a ha => mul_nonneg (hr a) (pow_nonneg (h₀ a (mem_erase.mp ha).2) _)

end SpinOverlap
#print axioms SpinOverlap.orth
#print axioms SpinOverlap.moments
#print axioms SpinOverlap.remainder
