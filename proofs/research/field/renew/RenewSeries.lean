import LocalTilt
import CyclicHeight

/-! The height transform of every block convolution, including the
empty sequence. The construction is finite at each height. -/
noncomputable section
open Finset Real IsingBand WindingBand IsingCyclic Filter Topology
open scoped Classical
namespace FieldParity.Local.Renew
variable {p : Pole.Law} {a c m κ h : ℝ}

/-- Ordinary convolution on nonnegative integer heights. -/
def conv (f g : ℕ → ℝ) (t : ℕ) :=
  ∑ i ∈ range (t+1), f i * g (t-i)

def weigh (a : ℝ) (f : ℕ → ℝ) (t : ℕ) := f t * exp (a*t)

theorem weigh_conv (a : ℝ) (f g : ℕ → ℝ) :
    weigh a (conv f g) = conv (weigh a f) (weigh a g) := by
  funext t
  simp only [conv,weigh,sum_mul]
  apply sum_congr rfl
  intro i hi
  have h := Nat.le_of_lt_succ (mem_range.mp hi)
  rw [mul_mul_mul_comm (f i),← exp_add,← mul_add,← Nat.cast_add,Nat.add_sub_of_le h]

theorem conv_hasSum {f g : ℕ → ℝ} {x y : ℝ} (hf : HasSum f x) (hg : HasSum g y) :
    HasSum (conv f g) (x*y) := by
  rw [← hf.tsum_eq,← hg.tsum_eq]
  exact hasSum_sum_range_mul_of_summable_norm hf.summable.norm hg.summable.norm

def total (p : Pole.Law) (b t : ℕ) := aug (Pole.blocks p b t)

theorem total_nonneg (hp : Pole.Positive p) (b t : ℕ) : 0 ≤ total p b t := by
  rw [total,aug_eq]
  exact sum_nonneg fun _ _ => hp.positive_block _ _ _

theorem total_succ (p : Pole.Law) (b : ℕ) :
    total p (b+1) = conv (Pole.layer p) (total p b) := by
  funext t
  simp only [total,conv,Pole.blocks,map_sum,map_mul]
  exact sum_congr rfl fun i _ => by rw [aug_eq (p i)]; rfl

theorem power_sum {ρ : ℝ} (H : HasSum (weigh a (Pole.layer p)) ρ) (b : ℕ) :
    HasSum (weigh a (total p b)) (ρ^b) := by
  induction b with
  | zero =>
    have h : weigh a (total p 0) = fun t => if t = 0 then (1:ℝ) else 0 := by
      funext t
      by_cases ht : t = 0 <;> simp [total,weigh,Pole.blocks,ht]
    rw [h,pow_zero]
    simpa using (hasSum_ite_eq (0:ℕ) (1:ℝ))
  | succ b ih =>
    rw [total_succ,weigh_conv,pow_succ']
    exact conv_hasSum H ih

/-- Tilted weight of all words ending at height t, formally one at zero. -/
def words (p : Pole.Law) (t : ℕ) := ∑ b ∈ range (t+1), total p b t

theorem words_sum (hp : Pole.Positive p) {ρ : ℝ}
    (H : HasSum (weigh a (Pole.layer p)) ρ) (hρ : ρ < 1) :
    HasSum (weigh a (words p)) (1 - ρ)⁻¹ := by
  have hr : 0 ≤ ρ := H.nonneg (fun j => mul_nonneg (Pole.layer_nonneg hp _) (exp_pos _).le)
  have hg := hasSum_geometric_of_lt_one hr hρ
  let f := fun z : ℕ × ℕ => weigh a (total p z.1) z.2
  have hn : 0 ≤ f := fun z => mul_nonneg (total_nonneg hp _ _) (exp_pos _).le
  have hs : Summable f := (summable_prod_of_nonneg hn).mpr
    ⟨fun b => (power_sum H b).summable,hg.summable.congr fun b => (power_sum H b).tsum_eq.symm⟩
  have he : weigh a (words p) = fun t => ∑' b, f (b,t) := by
    funext t
    rw [tsum_eq_sum (s:=range (t+1))]
    · rw [weigh,words,sum_mul]
      rfl
    · intro b hb
      simp only [mem_range] at hb
      simp [f,weigh,total,high_block hp b t (by omega)]
  rw [he]
  apply hs.prod_symm.prod.hasSum_iff.mpr
  have hcomm : (∑' t, ∑' b, f (b,t)) = ∑' b, ∑' t, f (b,t) :=
    Summable.tsum_comm (f:=fun b t => f (b,t)) hs
  apply hcomm.trans
  rw [← hg.tsum_eq]
  exact tsum_congr fun b => (power_sum H b).tsum_eq

end FieldParity.Local.Renew
#print axioms FieldParity.Local.Renew.words_sum
