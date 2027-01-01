import GlueSplit

/-! Free-component labels are constant inside the selected component.
The outside labels remain constrained by exactly the exterior graph. -/
noncomputable section
namespace FieldGlue.Split
open Finset IsingCover FieldParity
open scoped Classical
variable {V E W A : Type} {G : Graph V E} {N : Net W A}
variable (S : Split G N) (a : Charge A) (b : Config S.U S.B)

theorem valid (x : V → Bool) :
    Valid G (S.mix a b) x ↔ stays N a (x ∘ S.inside) ∧ Valid S.H b (x ∘ S.outside) := by
  constructor
  · intro h
    refine ⟨?_,?_⟩
    · intro e he
      have hk := h (.inr (S.emb e)) (by simpa)
      simpa [left,right,inside,emb,S.srcA,S.dstA] using hk
    · rintro (u|e) he
      · exact h (.inl (S.outside u)) (by simpa)
      · have hk := h (.inr (S.ext e)) (by simpa)
        simpa [left,right,outside,ext,S.srcB,S.dstB] using hk
  · rintro ⟨ha,hb⟩ (w|e) he
    · obtain ⟨i,rfl⟩ := S.vertices.surjective w
      cases i with
      | inl i => exact (he (S.at_in a b i)).elim
      | inr i => exact hb (.inl i) (by rwa [← S.at_out a b i])
    · obtain ⟨i,rfl⟩ := S.edges.surjective e
      rcases i with i | (i | i)
      · have h := ha i (by rwa [← S.at_A a b i])
        simpa [left,right,inside,S.srcA,S.dstA] using h
      · have h := hb (.inr i) (by rwa [← S.at_B a b i])
        simpa [left,right,outside,S.srcB,S.dstB] using h
      · exact (he (S.at_C a b i)).elim

variable [Fintype W]

theorem constants (w : W) (hc : connects N a) :
    (∑ x : W → Bool, if stays N a x then (1:ℝ) else 0) = 2 := by
  have he : ∑ x : W → Bool, (if stays N a x then (1:ℝ) else 0) =
      ∑ _ : Bool, (1:ℝ) := by
    rw [← sum_filter]
    refine sum_bij (fun x _ => x w) (fun _ _ => mem_univ _)
      (fun x hx y hy h => ?_) (fun b _ => ?_) (fun _ _ => rfl)
    · exact funext fun v => (hc x (mem_filter.mp hx).2 v w).trans
        (h.trans (hc y (mem_filter.mp hy).2 w v))
    · exact ⟨fun _ => b,mem_filter.mpr ⟨mem_univ _,fun _ _ => rfl⟩,rfl⟩
  rw [he,Fintype.sum_bool]; norm_num

variable [Fintype V] [Fintype E]

theorem gate_sum [DecidableEq V] (w : W) (hc : connects N a) :
    ∑ x, gate G (S.mix a b) x = 2 * ∑ y, gate S.H b y := by
  rw [← Equiv.sum_comp S.labels, Fintype.sum_prod_type,
    ← constants a w hc, sum_mul]
  apply sum_congr rfl
  intro x _
  rw [mul_sum]
  apply sum_congr rfl
  intro y _
  have he : Valid G (S.mix a b) (S.labels (x,y)) ↔ stays N a x ∧ Valid S.H b y := by
    rw [S.valid]
    simp [labels]
  by_cases ha : stays N a x
  · rw [ite_eq_left ha,one_mul]
    by_cases hb : Valid S.H b y
    · rw [valid_gate _ _ (he.mpr ⟨ha,hb⟩),valid_gate _ _ hb]
    · rw [gate_zero _ _ (fun h => hb (he.mp h).2),gate_zero _ _ hb]
  · rw [ite_eq_right ha,zero_mul,gate_zero _ _ (fun h => ha (he.mp h).1)]

end FieldGlue.Split
#print axioms FieldGlue.Split.valid
#print axioms FieldGlue.Split.constants
#print axioms FieldGlue.Split.gate_sum

