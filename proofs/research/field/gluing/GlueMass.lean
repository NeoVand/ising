import GlueLabel
import GlueFactors

/-! Marginal probability of a specific vertex set being a connected free
odd component. Summing the unrestricted exterior gives its squared
partition sum. No condition on the other odd components is imposed. -/
noncomputable section
namespace FieldGlue
open Finset IsingCover IsingCover.Graph FieldParity
open scoped Classical
variable {V E W A : Type} {G : Graph V E} {N : Net W A}
variable [Fintype V] [Fintype E] [Fintype W] [Fintype A] [DecidableEq V]

def prob (G : Graph V E) (z : Config V E) :=
  if FieldParity.Empty G z then mass G z / G.Z^2 else 0

namespace Split
variable (S : Split G N)

def occurs (f : Mask E) (z : Config V E) : Prop :=
  ∃ a b, ringState N a (f ∘ S.emb) ∧ z = S.mix a b

def tau := (2:ℝ)^Fintype.card W * S.H.Z / G.Z

omit [Fintype A] in
theorem tau_pos : 0 < S.tau :=
  div_pos (mul_pos (by positivity) S.H.Z_pos) G.Z_pos

theorem mass_eq (w : W) (a : Charge A) (b : Config S.U S.B) (h : connects N a) :
    mass G (S.mix a b) =
    internal (Fintype.card W) (edgeWt N a) * ((2:ℝ)^Fintype.card W)^2 * mass S.H b := by
  have hv := (Fintype.card_congr S.vertices).symm
  rw [Fintype.card_sum] at hv
  unfold FieldParity.mass
  rw [factor,gate_sum S a b w h,internal]
  simp only [Spin,Fintype.card_fun,Fintype.card_bool,Nat.cast_pow,Nat.cast_mul,Nat.cast_ofNat,hv,pow_add]
  field_simp

omit [Fintype V] [Fintype E] [Fintype W] [DecidableEq V] in
theorem occurs_iff (f : Mask E) (a : Charge A) (b : Config S.U S.B) :
    S.occurs f (S.mix a b) ↔ ringState N a (f ∘ S.emb) := by
  constructor
  · rintro ⟨a',b',h,he⟩
    rwa [(S.inject he).1]
  · exact fun h => ⟨a,b,h,rfl⟩

theorem marginal [DecidableEq E] (w : W) (f : Mask E) :
    (∑ z, prob G z * (if S.occurs f z then 1 else 0)) =
      oddMass N (f ∘ S.emb) * S.tau^2 := by
  let P := fun y : Charge A × Config S.U S.B => S.mix y.1 y.2
  let R := fun a => ringState N a (f ∘ S.emb)
  have hr : ∑ z, prob G z * (if S.occurs f z then 1 else 0) =
      ∑ y : Charge A × Config S.U S.B,
        if R y.1 ∧ FieldParity.Empty S.H y.2 then mass G (P y)/G.Z^2 else 0 := by
    have h z : prob G z * (if S.occurs f z then 1 else 0) =
        if FieldParity.Empty G z ∧ S.occurs f z then mass G z/G.Z^2 else 0 := by
      unfold prob
      split_ifs <;> simp_all
    simp_rw [h]
    rw [← sum_filter,← sum_filter]
    symm
    refine sum_bij (fun y _ => P y) ?_ ?_ ?_ (fun _ _ => rfl)
    · rintro ⟨a,b⟩ hy
      obtain ⟨ha,hb⟩ := (mem_filter.mp hy).2
      exact mem_filter.mpr ⟨mem_univ _,(S.empty_iff a b).mpr ⟨ha.1,hb⟩,⟨a,b,ha,rfl⟩⟩
    · rintro ⟨a,b⟩ _ ⟨a',b'⟩ _ he
      exact Prod.ext (S.inject he).1 (S.inject he).2
    · intro z hz
      obtain ⟨he,a,b,ha,rfl⟩ := (mem_filter.mp hz).2
      exact ⟨⟨a,b⟩,mem_filter.mpr ⟨mem_univ _,ha,((S.empty_iff a b).mp he).2⟩,rfl⟩
  have ht : S.tau^2 = ((2:ℝ)^Fintype.card W)^2/G.Z^2 * (S.H.Z^2) := by
    unfold tau
    rw [div_pow,mul_pow]; ring
  rw [hr,Fintype.sum_prod_type,oddMass,ht,partition S.H,sum_mul]
  apply sum_congr (by ext; simp)
  intro a _
  rw [← mul_assoc,mul_sum]
  apply sum_congr rfl
  intro b _
  change (if R a ∧ FieldParity.Empty S.H b then mass G (S.mix a b)/G.Z^2 else 0) =
    (if R a then _ else _) * _ * _
  by_cases ha : R a
  · simp only [ha,true_and,ite_true,S.mass_eq w a b ha.2.2]
    split <;> ring
  · simp [ha]

end Split
end FieldGlue
#print axioms FieldGlue.Split.tau_pos
#print axioms FieldGlue.Split.mass_eq
#print axioms FieldGlue.Split.occurs_iff
#print axioms FieldGlue.Split.marginal

