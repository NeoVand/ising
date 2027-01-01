import LocalDelete
import CyclicArcs

/-! A deletion potential on the original graph. Isolated spins still
carry their external field in onSet, so a one-site correction is essential. -/
noncomputable section
namespace FieldGlue
open Finset IsingCover FieldParity.Local Real
open scoped Classical
variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable (G : Graph V E)

def keep (A : Finset V) := univ.filter fun i => G.src i ∉ A ∧ G.dst i ∉ A
def pot (A : Finset V) := log (onSet G (keep G A)).Z - log G.Z - ∑ v ∈ A, log (cosh (G.h v))

theorem pot_zero : pot G ∅ = 0 := by
  simp [pot,keep,all_on]

structure Far (A B : Finset V) (d : ℕ) : Prop where
  disjoint : Disjoint A B
  edge : ∀ i, i ∈ keep G A ∨ i ∈ keep G B
  apart : ∀ i, i ∉ keep G B → ∀ j, j ∉ keep G A → Apart G (foot G i) (foot G j) d

omit [Fintype V] in
theorem keep_union (A B : Finset V) : keep G (A ∪ B) = keep G A ∩ keep G B := by
  ext
  simp [keep]
  tauto

theorem pot_bound (hK : ∀ i, 0 ≤ G.K i) {h : ℝ} (hp : 0 ≤ h) (hh : ∀ v, h ≤ G.h v)
    {A B : Finset V} {d : ℕ} (H : Far G A B d) (S : Finset V) :
    0 ≤ IsingCyclic.mixed (pot G) S A B ∧
    IsingCyclic.mixed (pot G) S A B ≤ (Fintype.card E:ℝ)^2 * cost h d := by
  let X := keep G (S ∪ A)
  let Y := keep G (S ∪ B)
  let T := Y \ X
  let U := X \ Y
  let R := keep G (S ∪ A ∪ B)
  have hR : R = X ∩ Y := by
    unfold R X Y
    simp only [keep_union]
    ext; simp; tauto
  have ht : R ∪ T = Y := by rw [hR];unfold T;ext;simp;tauto
  have hu : R ∪ U = X := by rw [hR];unfold U;ext;simp;tauto
  have hd : Disjoint U T := by
    exact disjoint_left.mpr (fun i hi hj => (mem_sdiff.mp hi).2 (mem_sdiff.mp hj).1)
  have hall : R ∪ T ∪ U = keep G S := by
    rw [ht]
    unfold U X Y
    simp only [keep_union]
    ext i
    have hr := H.edge i
    simp only [mem_union,mem_sdiff,mem_inter]
    tauto
  have sep : ∀ i ∈ U, ∀ j ∈ T, Apart G (foot G i) (foot G j) d := by
    intro i hi j hj
    unfold U X Y at hi
    unfold T X Y at hj
    simp only [keep_union,mem_sdiff,mem_inter] at hi hj
    exact H.apart i (fun h' => hi.2 ⟨hi.1.1,h'⟩) j (fun h' => hj.2 ⟨hj.1.1,h'⟩)
  obtain ⟨hl,hr⟩ := mixed G hK hp hh R T U (fun _ _ => d) sep
  unfold cross at hl hr
  rw [sdiff_eq_self_of_disjoint hd,hall,ht,hu] at hl hr
  have hf := sum_union_inter (s₁:=S ∪ A) (s₂:=S ∪ B) (f:=fun v => log (cosh (G.h v)))
  rw [show S ∪ A ∪ (S ∪ B) = S ∪ A ∪ B by ext;simp;tauto,
    show (S ∪ A) ∩ (S ∪ B) = S by
      ext i
      have hm : i ∈ A → i ∉ B := fun h' => disjoint_left.mp H.disjoint h'
      simp;tauto] at hf
  have hc : (∑ _i ∈ U, ∑ _j ∈ T, cost h d) ≤ (Fintype.card E:ℝ)^2 * cost h d := by
    rw [sq, mul_assoc]
    exact (sum_le_sum_of_subset_of_nonneg (subset_univ U)
      (fun _ _ _ => sum_nonneg (fun _ _ => (cost_pos _ _).le))).trans
      ((sum_le_sum (fun _ _ => sum_le_sum_of_subset_of_nonneg (subset_univ T)
        (fun _ _ _ => (cost_pos _ _).le))).trans_eq (by simp))
  unfold R X Y at hl hr
  unfold IsingCyclic.mixed pot
  constructor <;> linarith only [hl,hr.trans hc,hf]

end FieldGlue
#print axioms FieldGlue.pot_zero
#print axioms FieldGlue.keep_union
#print axioms FieldGlue.pot_bound

