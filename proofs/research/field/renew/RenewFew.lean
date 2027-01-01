import RenewCuts
import OpeningCone

/-! Charge every short word to the few-cone-point event on actual
two-source configurations. This step does not count links. -/
noncomputable section
open Finset Real IsingBand WindingBand IsingCyclic Filter Topology
open scoped Classical
namespace FieldParity.Local.Renew
variable {p : Pole.Law} {a c m κ h : ℝ}
open TilePressure IsingWind.Flat
variable {A : Type} {B : ℕ} {D ν σ K : ℝ} {E : Alphabet A B}
variable {P : E.Physical κ h m} {X : Type} [NormedAddCommGroup X]
variable {proj : Cubic → X} {ap : ℝ}

def tips (proj : Cubic → X) (ap : ℝ) (z : Pattern) :=
  (Opening.tips proj (fun v => v 0) ap z.sites).card

/-- A tail estimate stated only for finite samples, before the renewal
construction. The extra unit in the threshold counts the first endpoint. -/
def FewTips (proj : Cubic → X) (ap κ h m ν σ K : ℝ) :=
  ∀ t : ℕ, 0 < t → ∀ u, ∀ S : Finset Pattern,
    (∀ z ∈ S, z.legal (point t u) 0) →
    (∀ z ∈ S, (tips proj ap z : ℝ) < ν*t + 1) →
    (∑ z ∈ S, z.weight κ h) * exp (m*t) ≤ K * rate σ t

theorem few_of_tips
    (count : ∀ w, w ≠ [] → tips proj ap (P.encode w) ≤ w.length + 1)
    (H : FewTips proj ap κ h m ν σ K) : P.Few ν σ K := by
  intro t ht u
  let W := P.witness ht u
  let T := (Σ i, Σ y : (W.G i).X, W.J i y)
  let S := univ.filter fun z : T => ((W.G z.1).M:ℝ) < ν*t
  have hx : ∀ z ∈ S.image W.pattern, (tips proj ap z : ℝ) < ν*t + 1 := by
    intro z hz
    obtain ⟨⟨i,y,_⟩,hi,rfl⟩ := mem_image.mp hz
    let v : E.Raw i.val t u := y
    have he : v.val ≠ [] := List.ne_nil_of_length_pos
      (v.property.1.symm ▸ (show 0 < i.val from (mem_Icc.mp i.property).1))
    have hc := count v.val he
    rw [v.property.1] at hc
    have hi' : (i.val:ℝ) < ν*t := (mem_filter.mp hi).2
    exact lt_of_le_of_lt (by exact_mod_cast hc : (tips proj ap (P.encode v.val):ℝ) ≤ i.val+1)
      (by linarith)
  have he := H t ht u (S.image W.pattern) (by
    intro z hz
    obtain ⟨y,_,rfl⟩ := mem_image.mp hz
    exact W.valid y) hx
  rw [sum_image W.inject.injOn] at he
  simp_rw [← P.open_eq]
  apply le_trans _ he
  unfold S T
  rw [sum_filter,Fintype.sum_sigma,sum_mul]
  change (∑ i, if ((W.G i).M:ℝ) < ν*t then openBatch (W.G i) else 0) ≤ _
  apply le_of_eq
  apply sum_congr rfl
  intro i _
  rw [Fintype.sum_sigma]
  by_cases hi : ((W.G i).M:ℝ) < ν*t
  · simp only [ite_eq_left hi,← W.exact_weight,← sum_mul]
    rw [mul_assoc,rate,← exp_add,neg_mul,neg_add_cancel,exp_zero,mul_one]
    rfl
  simp only [ite_eq_right hi,sum_const_zero,zero_mul]

end FieldParity.Local.Renew
#print axioms FieldParity.Local.Renew.few_of_tips
