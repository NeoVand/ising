import CyclicSuffix
/-! Count all individual marked words and then collect the contribution
with b blocks. This is the coefficient to identify with a convolution. -/
noncomputable section
namespace IsingCyclic
open Finset Real
open scoped Classical

variable {M : ℕ} [NeZero M] {X : Type} [Fintype X] {P : Profile M X}
variable {D a c : ℝ}

abbrev Rooted (_P : Profile M X) (b : ℕ) :=
  {z : X × Links M // linear z.2 ∧ (cuts z.2).card = b}



def rootMass (P : Profile M X) (b : ℕ) :=
  ∑ z : Rooted P b, term P z.val.1 z.val.2

omit [NeZero M] in
theorem rootMass_eq (P : Profile M X) (b : ℕ) : rootMass P b =
    ∑ x, ∑ s, if linear s ∧ (cuts s).card = b then term P x s else 0 := by
  unfold rootMass Rooted
  rw [← Fintype.sum_prod_type (fun (z : X × Links M) =>
    if linear z.2 ∧ (cuts z.2).card = b then term P z.1 z.2 else 0)]
  rw [← sum_filter]
  exact (sum_subtype _ (fun z => by simp) (fun z : X × Links M => term P z.1 z.2)).symm

theorem by_count (P : Profile M X) {t : ℕ} (ht : M ≤ t) :
    linearSum P = ∑ b ∈ range t, (((b+1:ℕ):ℝ)⁻¹) * rootMass P (b+1) := by
  unfold linearSum
  simp_rw [rootMass_eq,mul_sum]
  rw [sum_comm (s := range t)]
  apply sum_congr rfl
  intro x _
  rw [sum_comm (s := range t)]
  apply sum_congr rfl
  intro s _
  by_cases hs : linear s
  · have hp := cut_pos hs
    have hu : (cuts s).card ≤ M := by simpa using card_le_univ (cuts s)
    rw [sum_eq_single_of_mem ((cuts s).card-1) (mem_range.mpr (by omega))]
    · simp [hs,Nat.sub_add_cancel hp,div_eq_mul_inv,mul_comm]
    · intro i _ hi
      rw [ite_eq_right (by omega),mul_zero]
  · simp [hs]

def exponent (D a : ℝ) := save (enlarge D a) a (exp (-a))

def costFactor (D a : ℝ) := exp (scale (enlarge D a) (exp (-a)))

def Uniform (D a c : ℝ) : Prop :=
  0 < c ∧ ∀ (M : ℕ) [NeZero M] (X : Type) (P : Profile M X), Suffix P D a →
    ∀ (x : X) (b : ℕ),
    (∑ s, if (cuts s).card ≤ b then term P x s else 0) ≤
      exp (a*b + (exponent D a - c*M)) * whole P x

theorem uniform (D : ℝ) (ha : 0 < a) : ∃ c, Uniform D a c := by
  obtain ⟨c,hc,H⟩ := few_exponential (enlarge D a) ha (exp_pos (-a)).le
    (exp_lt_one_iff.mpr (by linarith))
  exact ⟨c,hc,fun M _ _ _ h x b => H M _ _ (h.tail x) b⟩

theorem Uniform.cover (U : Uniform D a c) (H : Suffix P D a) :
    0 ≤ failure P ∧ failure P ≤ exp (exponent D a-c*M) * ∑ x, whole P x := by
  unfold failure
  constructor
  · exact sum_nonneg fun x _ => sum_nonneg fun s _ => ite_nonneg (H.valid.nonneg _ _) le_rfl
  · rw [mul_sum]
    exact sum_le_sum fun x _ => by simpa using U.2 M X P H x 0

theorem Uniform.blocks (U : Uniform D a c) (H : Suffix P D a) (b : ℕ) :
    rootMass P b ≤ (exp (a*b + (exponent D a-c*M)) * costFactor D a) * ∑ x, openWord P x := by
  rw [rootMass_eq,mul_sum]
  apply sum_le_sum
  intro x _
  rw [mul_assoc]
  refine le_trans (le_trans ?_ (U.2 M X P H x b))
    (mul_le_mul_of_nonneg_left (H.openBound x) (exp_pos _).le)
  apply sum_le_sum
  intro s _
  split
  · rename_i hs
    rw [ite_eq_left hs.2.le]
  · exact ite_nonneg (H.valid.nonneg _ _) le_rfl

end IsingCyclic
#print axioms IsingCyclic.rootMass_eq
#print axioms IsingCyclic.by_count
#print axioms IsingCyclic.uniform
#print axioms IsingCyclic.Uniform.cover
#print axioms IsingCyclic.Uniform.blocks

