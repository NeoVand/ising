import LocalDelete

/-! Arbitrary nonnegative bond weakening. Each bond is split into two
parallel copies. Removing the second copy leaves the smaller coupling
and the full pair reproduces exactly the original spin weight. -/
noncomputable section
namespace FieldParity.Local.Zero
open IsingCover Real Finset
open scoped Classical
variable {V E : Type} (G : Graph V E) (k : E → ℝ)

def weaken : Graph V E := {G with K := k}

def parallel : Graph V (E ⊕ E) where
  src := Sum.elim G.src G.src
  dst := Sum.elim G.dst G.dst
  h := G.h
  K := Sum.elim k (fun i => G.K i - k i)

variable [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

omit [DecidableEq V] [DecidableEq E] in
theorem parallel_weight (s : Spin V) :
    (parallel G k).weight s = G.weight s := by
  rw [Graph.weight,Graph.weight,Fintype.prod_sum_type,← prod_mul_distrib]
  apply congrArg ((∏ v, field (G.h v) (s v)) * ·)
  apply prod_congr rfl
  intro i _
  simp only [parallel,Sum.elim_inl,Sum.elim_inr,interaction,← exp_add]
  congr 1
  ring

omit [DecidableEq V] in
theorem weaken_weight (s : Spin V) :
    (onSet (parallel G k) (univ.image Sum.inl)).weight s = (weaken G k).weight s := by
  rw [Graph.weight,Graph.weight,Fintype.prod_sum_type]
  simp [parallel,weaken,onSet,interaction]

omit [DecidableEq E] in
theorem avg_of_eq {J : Type} [Fintype J] (H : Graph V J)
    (he : ∀ s, G.weight s = H.weight s) (A : Finset V) : avg G A = avg H A := by
  simp only [avg,spinSum,Graph.Z,he]

theorem weaken_le (hk : ∀ i, 0 ≤ k i) (hs : ∀ i, k i ≤ G.K i)
    (hh : ∀ v, 0 ≤ G.h v) (A : Finset V) :
    avg (weaken G k) A ≤ avg G A := by
  have hp : ∀ j, 0 ≤ (parallel G k).K j := by
    rintro (i|i)
    · exact hk i
    · exact sub_nonneg.mpr (hs i)
  have ht := monotone (parallel G k) hp hh (univ.image Sum.inl) A
  rwa [avg_of_eq _ _ (weaken_weight G k),avg_of_eq _ _ (parallel_weight G k)] at ht

end FieldParity.Local.Zero
#print axioms FieldParity.Local.Zero.parallel_weight
#print axioms FieldParity.Local.Zero.weaken_weight
#print axioms FieldParity.Local.Zero.avg_of_eq
#print axioms FieldParity.Local.Zero.weaken_le

