import PoleLog
import ShiftCoefficient
import Mathlib.Algebra.MonoidAlgebra.Basic

/-! The block law at each positive height has finite transverse support.
Its convolution is multiplication in the additive monoid algebra. -/
noncomputable section
open Finset IsingBand WindingBand
namespace Pole
abbrev Layer := AddMonoidAlgebra ℝ Offset
abbrev Law := ℕ → Layer

def blocks (p : Law) : ℕ → Law
  | 0 => fun t => if t = 0 then 1 else 0
  | b+1 => fun t => ∑ j ∈ range (t+1), p j * blocks p b (t-j)

def unrooted (p : Law) (t : ℕ) : Layer :=
  ∑ b ∈ range t, (((b+1:ℕ):ℝ)⁻¹) • blocks p (b+1) t

def amplitude (p : Law) (m : ℝ) (t : ℕ) (u : Offset) :=
  rate m t * ((t:ℝ) * (unrooted p t).coeff u)

variable {n : ℕ} [NeZero n]

def offsetChar (q : Mom n) : AddChar Offset ℂ where
  toFun u := physicalGrid n q (residue n u)
  map_zero_eq_one' := by simp [residue]; exact AddChar.map_zero_eq_one (physicalGrid n q)
  map_add_eq_mul' u v := by
    rw [← AddChar.map_add_eq_mul]
    simp [residue]

def eval (q : Mom n) : Layer →ₐ[ℝ] ℂ :=
  AddMonoidAlgebra.lift ℝ ℂ Offset (offsetChar q).toMonoidHom

theorem eval_eq (q : Mom n) (a : Layer) (B : Finset Offset)
    (hs : ∀ z, z ∉ B → a.coeff z = 0) :
    eval q a = transform (physicalGrid n) B a.coeff q := by
  rw [eval,AddMonoidAlgebra.lift_apply',Finsupp.sum]
  have hi : a.coeff.support ⊆ B := fun z hz =>
    by_contra fun h => (Finsupp.mem_support_iff.mp hz) (hs z h)
  refine (sum_subset hi ?_).trans ?_
  · intro z _ hz
    rw [Finsupp.notMem_support_iff.mp hz,map_zero,zero_mul]
  · apply sum_congr rfl
    intro z _
    exact mul_comm _ _

variable {p : Law} {q : Mom n} {F : ℂ → ℂ}

/-- Only the single-block coefficients are inputs. -/
theorem block_coeff (hf : AnalyticAt ℂ F 0) (hp : ∀ j, eval q (p j) = jet F j)
    (b t : ℕ) : eval q (blocks p b t) = jet (F^b) t := by
  induction b generalizing t with
  | zero =>
    by_cases h : t = 0
    · simp [blocks,h]
    · simp [blocks,h,jet,show (1:ℂ → ℂ) = fun _ => 1 from rfl,iteratedDeriv_const]
  | succ b ih =>
    rw [blocks,map_sum,pow_succ',jet_mul hf (hf.pow _)]
    exact sum_congr rfl fun j _ => by rw [map_mul,hp,ih]

theorem unrooted_coeff (hf : AnalyticAt ℂ F 0) (h0 : F 0 = 0)
    (hp : ∀ j, eval q (p j) = jet F j) (t : ℕ) :
    eval q (unrooted p t) = coeff (1-F) t := by
  rw [unrooted,map_sum,log_expansion hf h0]
  exact sum_congr rfl fun b _ => by
    rw [map_smul,block_coeff hf hp,Complex.real_smul,Complex.ofReal_inv,
      Complex.ofReal_natCast,div_eq_inv_mul]

theorem identify (m : ℝ) (t : ℕ) (B : Finset Offset)
    (hs : ∀ z, z ∉ B → (unrooted p t).coeff z = 0)
    (hf : AnalyticAt ℂ F 0) (h0 : F 0 = 0) (hp : ∀ j, eval q (p j) = jet F j) :
    transform (physicalGrid n) B (amplitude p m t) q =
      (rate m t:ℂ) * ((t:ℂ)*coeff (1-F) t) := by
  rw [← unrooted_coeff hf h0 hp, eval_eq q _ B hs]
  simp only [transform,amplitude,Complex.ofReal_mul,Complex.ofReal_natCast,mul_sum]
  exact sum_congr rfl fun _ _ => by ring

end Pole
#print axioms Pole.eval_eq
#print axioms Pole.block_coeff
#print axioms Pole.unrooted_coeff
#print axioms Pole.identify
