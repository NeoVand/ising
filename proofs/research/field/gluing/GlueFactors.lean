import GlueSplit

/-! Split the local products before imposing the spin characters. -/
noncomputable section
namespace FieldGlue.Split
open Finset IsingCover FieldParity
open scoped Classical
variable {V E W A : Type} {G : Graph V E} {N : Net W A}
variable (S : Split G N) (a : Charge A) (b : Config S.U S.B)
variable [Fintype V] [Fintype E] [Fintype W] [Fintype A]

theorem product (f : Bonds V E → ℝ) :
    ∏ i, f i =
      ((∏ w, f (.inl (S.inside w))) * ∏ u, f (.inl (S.outside u))) *
      ((∏ i, f (.inr (S.emb i))) * ((∏ i, f (.inr (S.ext i))) *
        ∏ i, f (.inr (S.crossEdge i)))) := by
  rw [Fintype.prod_sum_type,← Equiv.prod_comp S.vertices,← Equiv.prod_comp S.edges]
  simp only [Fintype.prod_sum_type]
  rfl

theorem factor : coeff G (S.mix a b) = edgeWt N a * coeff S.H b := by
  unfold coeff edgeWt
  rw [S.product,Fintype.prod_sum_type]
  simp only [at_in,at_out,at_A,at_B,at_C]
  simp only [J,Sum.elim_inl,Sum.elim_inr,
    c,prod_const_one,one_mul,mul_one,outside,emb,ext,S.hB,S.KA,S.KB]
  ring

theorem border (x : V → Bool) :
    boundary G (S.mix a b) x = bd N a (x ∘ S.inside) * boundary S.H b (x ∘ S.outside) := by
  unfold boundary bd sign
  rw [S.product,Fintype.prod_sum_type]
  simp only [at_in,at_out,at_A,at_B,at_C]
  simp only [left,right,Sum.elim_inl,Sum.elim_inr,
    show ∀ d, phase none d = 1 by intro d; rfl,
    prod_const_one,one_mul,mul_one,inside,outside,emb,ext,S.srcA,S.dstA,S.srcB,S.dstB,
    gradient,Function.comp_apply]
  ring

theorem empty_iff : Empty G (S.mix a b) ↔ sourceless N a ∧ Empty S.H b := by
  constructor
  · intro h
    constructor
    · intro x
      have he := h (S.paste x (fun _ => false))
      have hb : boundary S.H b (fun _ => false) = 1 := valid_even S.H b
        (by intro i _; cases i <;> rfl)
      rwa [border,paste_in,paste_out,hb,mul_one] at he
    · intro y
      have he := h (S.paste (fun _ => false) y)
      rwa [border,paste_in,paste_out,bd_constant,one_mul] at he
  · rintro ⟨h₁,h₂⟩ x
    rw [border,h₁,h₂,mul_one]

def indicator := S.paste (fun _ => true) (fun _ => false)

theorem flux_in (f : Mask E) :
    flux G (S.mix a b) f S.indicator = sign a (f ∘ S.emb) := by
  unfold flux sign
  rw [S.product]
  have hi w : S.indicator (S.inside w) = true := by
    simp [indicator,paste,inside]
  have ho u : S.indicator (S.outside u) = false := by
    simp [indicator,paste,outside]
  have hA i : S.indicator (G.src (S.emb i)) = true := by
    rw [emb,S.srcA];exact hi _
  have hB i : S.indicator (G.src (S.ext i)) = false := by
    rw [ext,S.srcB];exact ho _
  simp [left,twist,hA,hB,phase,ε]

end FieldGlue.Split
#print axioms FieldGlue.Split.product
#print axioms FieldGlue.Split.factor
#print axioms FieldGlue.Split.border
#print axioms FieldGlue.Split.empty_iff
#print axioms FieldGlue.Split.flux_in

