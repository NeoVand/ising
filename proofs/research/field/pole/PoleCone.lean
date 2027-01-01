import PoleFourier
/-! Finite support of all renewal powers and of the unrooted coefficient.
The fixed square window for a layer of side n works at t=n and t=2n. -/
noncomputable section
open Finset IsingBand WindingBand
namespace Pole
variable {B t b n : ℕ} {x u : Offset} {p : Law}

def Cone (p : Law) (B : ℕ) : Prop :=
  ∀ j x, (p j).coeff x ≠ 0 → x ∈ window B j

theorem block_step (p : Law) (b t : ℕ) (x : Offset) :
    (blocks p (b+1) t).coeff x = ∑ j ∈ range (t+1),
       ∑ u ∈ (p j).coeff.support, (p j).coeff u * (blocks p b (t-j)).coeff (-u+x) := by
  rw [blocks,AddMonoidAlgebra.coeff_sum,Finsupp.finsetSum_apply]
  simp only [AddMonoidAlgebra.coeff_mul_apply_left,Finsupp.sum]

theorem unrooted_apply (p : Law) (t : ℕ) (x : Offset) :
    (unrooted p t).coeff x =
      ∑ b ∈ range t, (((b+1:ℕ):ℝ)⁻¹) * (blocks p (b+1) t).coeff x := by
  simp only [unrooted,AddMonoidAlgebra.coeff_sum,Finsupp.finsetSum_apply,
    AddMonoidAlgebra.coeff_smul_apply,smul_eq_mul]

theorem window_add {j : ℕ} (hj : j ≤ t) (hu : u ∈ window B j)
    (hv : -u+x ∈ window B (t-j)) : x ∈ window B t := by
  simp only [window,mem_product,mem_Icc,Prod.fst_add,Prod.fst_neg,Prod.snd_add,Prod.snd_neg,
    Nat.cast_sub hj,mul_sub] at hu hv ⊢
  omega

theorem block_zero (p : Law) (t : ℕ) (x : Offset) :
    (blocks p 0 t).coeff x = if t = 0 ∧ x = 0 then 1 else 0 := by
  by_cases ht : t = 0 <;> simp [blocks,ht,AddMonoidAlgebra.one_def,Finsupp.single_apply,eq_comm]

theorem Cone.blocks (hc : Cone p B) (b t : ℕ) (x : Offset) (hx : x ∉ window B t) :
    (_root_.Pole.blocks p b t).coeff x = 0 := by
  induction b generalizing t x with
  | zero =>
    rw [block_zero,ite_eq_right]
    rintro ⟨rfl,rfl⟩
    exact hx (by simp [window]; rfl)
  | succ b ih =>
    rw [block_step]
    refine sum_eq_zero fun j hj => sum_eq_zero fun u hu => ?_
    have ha := hc j u (Finsupp.mem_support_iff.mp hu)
    rw [ih (t-j) (-u+x) (fun h => hx (window_add (Nat.le_of_lt_succ (mem_range.mp hj)) ha h)),
      mul_zero]

theorem Cone.supported (hc : Cone p B) (ht : t ≤ 2*n) (x : Offset)
    (hx : x ∉ window (2*B) n) : (unrooted p t).coeff x = 0 := by
  have hi : x ∉ window B t := by
    intro hh
    apply hx
    have H : (B:ℤ)*t ≤ ((2*B:ℕ):ℤ)*n := by
      have h : B*t ≤ (2*B)*n := (Nat.mul_le_mul_left B ht).trans (le_of_eq (by ring))
      exact_mod_cast h
    simp only [window,mem_product,mem_Icc] at hh ⊢
    omega
  rw [unrooted_apply]
  exact sum_eq_zero fun b _ => by rw [hc.blocks _ _ _ hi,mul_zero]

end Pole
#print axioms Pole.block_step
#print axioms Pole.unrooted_apply
#print axioms Pole.window_add
#print axioms Pole.block_zero
#print axioms Pole.Cone.blocks
#print axioms Pole.Cone.supported
