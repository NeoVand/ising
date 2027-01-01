import RenewAtlas
import LocalWitness
import SlabAxis

/-! Identify an atlas with the open physical configurations. Bond states
are included in the letters, so every nonempty word records one pattern. -/
noncomputable section
open Finset Real IsingBand WindingBand IsingCyclic Filter Topology
open scoped Classical
namespace FieldParity.Local.Renew
variable {p : Pole.Law} {a c m κ h : ℝ}
open IsingWind.Flat TilePressure
variable {A : Type} {B : ℕ} (E : Alphabet A B)
namespace Alphabet
variable {t M : ℕ} {u : Offset}

def F (P : List A → Pattern) (κ h m : ℝ) (w : List A) : ℝ :=
  if w = [] then 1 else (P w).weight κ h * exp (m*(w.map E.height).sum)

structure Physical (κ h m : ℝ) where
  encode : List A → Pattern
  unique : ∀ w v, w ≠ [] → v ≠ [] → encode w = encode v → w = v
  valid : ∀ w, w ≠ [] →
    (encode w).legal (point (w.map E.height).sum (w.map E.shift).sum) 0
  factor : ∀ w x, E.F encode κ h m (w++[x]) = E.F encode κ h m w * E.ψ w x

namespace Physical
variable {E} (P : E.Physical κ h m)
include P

theorem telescopes (y : E.Raw M t u) :
    openWord (E.profile M t u) y = E.F P.encode κ h m y.val := by
  let f : ℕ → ℝ := fun j => if hj : j < y.val.length then
    E.ψ (y.val.take j) y.val[j] else 1
  have eqn (n : ℕ) (hn : n ≤ y.val.length) :
      (∏ j ∈ range n, f j) = E.F P.encode κ h m (y.val.take n) := by
    induction n with
    | zero => simp [F]
    | succ n ih =>
      rw [prod_range_succ,ih (by omega),List.take_succ_eq_append_getElem hn,P.factor]
      simp only [f,dite_eq_left (show n < y.val.length from hn)]
  have he := eqn M y.property.1.ge
  rw [List.take_of_length_le y.property.1.le] at he
  rw [← he,← Fin.prod_univ_eq_prod_range f M]
  apply prod_congr rfl
  intro i _
  have hi : i.val < y.val.length := i.isLt.trans_eq y.property.1.symm
  simp only [profile,value,last,Nat.sub_eq_zero_of_le (List.length_take_le i.val y.val),
    List.drop_zero,f,dite_eq_left hi,atPos]

theorem physical_weight (y : E.Raw M t u) (ht : 0 < t) :
    openWord (E.profile M t u) y * rate m t = (P.encode y.val).weight κ h := by
  have hn : y.val ≠ [] := by
    intro he
    have hy := y.property.2.1
    rw [he] at hy
    simp at hy
    omega
  rw [P.telescopes,F,ite_eq_right hn,y.property.2.1,rate,mul_assoc,← exp_add,
    neg_mul,add_neg_cancel,exp_zero,mul_one]

def witness (ht : 0 < t) (u : Offset) : Witnesses E.law κ h m t u where
  I := Span t
  fi := inferInstance
  A := A × ℕ
  G := E.batch t u
  B := E.book
  chart := E.atlas ht u
  J _ _ := Unit
  fj _ _ := inferInstance
  pattern z := P.encode (show E.Raw z.1.val t u from z.2.1).val
  inject := by
    rintro ⟨i,y,⟨⟩⟩ ⟨j,z,⟨⟩⟩ he
    change E.Raw i.val t u at y
    change E.Raw j.val t u at z
    have ne {k : Span t} (v : E.Raw k.val t u) : v.val ≠ [] := by
      apply List.ne_nil_of_length_pos
      rw [v.property.1]
      exact (mem_Icc.mp k.property).1
    have hv := P.unique y.val z.val (ne y) (ne z) he
    have hij : i = j := Subtype.ext
      (y.property.1.symm.trans ((congrArg List.length hv).trans z.property.1))
    subst j
    have h' : y = z := Subtype.ext hv
    subst z
    rfl
  valid := by
    rintro ⟨i,y,⟨⟩⟩
    change E.Raw i.val t u at y
    have hy : y.val ≠ [] := List.ne_nil_of_length_pos
      (y.property.1.symm ▸ (show 0 < i.val from (mem_Icc.mp i.property).1))
    simpa only [y.property.2.1,y.property.2.2] using P.valid y.val hy
  exact_weight := by
    intro i y
    rw [Fintype.sum_unique]
    exact P.physical_weight (M:=i.val) (u:=u) y ht

def endpoint (hk : 0 < κ) (hh : 0 ≤ h)
    (hm : m = lengthRate hk hh (axis 0)) (ht : 0 < t) (u : Offset) :
    OpenAt E.law t u := by
  refine ⟨Span t,inferInstance,A × ℕ,E.batch t u,E.book,E.atlas ht u,?_⟩
  let W := P.witness ht u
  have he : point t u ≠ 0 := by
    intro hzero
    have := congrFun hzero 0
    simp [point] at this
    omega
  have hu := dominated hk.le hh he W.inject W.valid
  have hb : (∑ i, openBatch (W.G i)) * rate m t ≤ corr κ h t u := by
    simpa only [Fintype.sum_sigma,openBatch,sum_mul,W.exact_weight,corr] using hu
  apply le_of_mul_le_mul_right _ (rate_pos m t)
  rw [one_mul]
  apply hb.trans
  rw [hm]
  exact axial_projection hk hh t u

end Physical
end Alphabet
end FieldParity.Local.Renew
#print axioms FieldParity.Local.Renew.Alphabet.Physical.witness
#print axioms FieldParity.Local.Renew.Alphabet.Physical.endpoint
