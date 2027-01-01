import GlueDelete
import GlueRing

/-! Match the torus deletion potential used for the four mixed
differences to the actual partition-ratio normalization of a ring. -/
noncomputable section
namespace FieldGlue.Split
open Finset IsingCover FieldParity.Local Real
open scoped Classical
variable {V E W A : Type} {G : Graph V E} {N : Net W A}
variable [Fintype V] [Fintype E] [Fintype W] [Fintype A] [DecidableEq V] [DecidableEq E]
variable (S : Split G N)

def region := univ.image S.inside

omit [Fintype V] [Fintype E] [Fintype A] [DecidableEq E] in
theorem region_in (w : W) : S.inside w ∈ S.region := mem_image_of_mem _ (mem_univ _)

omit [Fintype V] [Fintype E] [Fintype A] [DecidableEq E] in
theorem region_out (u : S.U) : S.outside u ∉ S.region := by
  intro h
  obtain ⟨w,_,he⟩ := mem_image.mp h
  cases S.vertices.injective he

omit [Fintype V] [DecidableEq E] [Fintype A] in
theorem retained (u : A ⊕ (S.B ⊕ S.C)) :
    S.edges u ∈ keep G S.region ↔ ∃ j, u = Sum.inr (Sum.inl j) := by
  simp only [keep,mem_filter,mem_univ,true_and]
  rcases u with e|e|e
  · simp [S.srcA,show ∀ w, S.vertices (.inl w) ∈ S.region from S.region_in]
  · simp [S.srcB,S.dstB,show ∀ u, S.vertices (.inr u) ∉ S.region from S.region_out]
  · obtain ⟨w,u,h|h⟩ := S.cross e
    · simp [h.1,show S.vertices (.inl w) ∈ S.region from S.region_in w]
    · simp [h.1,show S.vertices (.inl w) ∈ S.region from S.region_in w]

def states : Spin V ≃ Spin W × Spin S.U :=
  (S.vertices.symm.arrowCongr (Equiv.refl Bool)).trans
    (Equiv.sumArrowEquivProdArrow W S.U Bool)

def single (x : Spin W) := ∏ w, field (G.h (S.inside w)) (x w)

theorem factor_field (z : Spin V) :
    (onSet G (keep G S.region)).weight z =
      S.single (S.states z).1 * S.H.weight (S.states z).2 := by
  simp only [Graph.weight,onSet]
  rw [← Equiv.prod_comp S.vertices,← Equiv.prod_comp S.edges,
    Fintype.prod_sum_type,Fintype.prod_sum_type,Fintype.prod_sum_type]
  simp only [S.retained,Sum.inl_ne_inr,Sum.inr_ne_inl,Sum.inl.injEq,Sum.inr.injEq,exists_false,ite_false,
    exists_eq',ite_true,S.srcB,S.dstB,S.KB,S.hB]
  have hi (a b) : interaction 0 a b = 1 := by simp [interaction]
  simp only [hi,prod_const_one,mul_one,one_mul,mul_assoc]
  rfl

omit [Fintype V] [Fintype E] [Fintype A] [DecidableEq V] [DecidableEq E] in
theorem isolated :
    ∑ x, S.single x = (2:ℝ)^Fintype.card W * ∏ w, cosh (G.h (S.inside w)) := by
  classical
  have he (h : ℝ) : (∑ i : Bool, field h i) = 2*cosh h := by
    simp [field,spin,cosh_eq]
    ring
  unfold single
  rw [← Fintype.prod_sum (fun w i => field (G.h (S.inside w)) i)]
  simp_rw [he]
  rw [prod_mul_distrib,prod_const,card_univ]

theorem partition :
    (onSet G (keep G S.region)).Z =
      ((2:ℝ)^Fintype.card W * ∏ w, cosh (G.h (S.inside w))) * S.H.Z := by
  rw [Graph.Z,← S.isolated,Graph.Z,sum_mul]
  refine (Fintype.sum_equiv S.states _
    (fun u => S.single u.1 * S.H.weight u.2) S.factor_field).trans ?_
  simp_rw [Fintype.sum_prod_type,mul_sum]

theorem pot_region : pot G S.region = log S.tau := by
  have hi : Function.Injective S.inside :=
    fun _ _ h => Sum.inl.inj (S.vertices.injective h)
  have hp : 0 < ∏ w, cosh (G.h (S.inside w)) := prod_pos (fun _ _ => cosh_pos _)
  have h2 : 0 < (2:ℝ)^Fintype.card W := by positivity
  rw [pot,S.partition,tau,log_div (mul_pos h2 S.H.Z_pos).ne' G.Z_pos.ne',
    log_mul (mul_pos h2 hp).ne' S.H.Z_pos.ne',log_mul h2.ne' hp.ne',
    log_mul h2.ne' S.H.Z_pos.ne',log_prod (fun _ _ => (cosh_pos _).ne'),region,
    sum_image hi.injOn]
  ring

end FieldGlue.Split
#print axioms FieldGlue.Split.region_in
#print axioms FieldGlue.Split.region_out
#print axioms FieldGlue.Split.retained
#print axioms FieldGlue.Split.factor_field
#print axioms FieldGlue.Split.isolated
#print axioms FieldGlue.Split.partition
#print axioms FieldGlue.Split.pot_region

