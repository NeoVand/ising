import GlueDelete
import LocalPattern

/-! Removing distant live bonds changes the deletion potential only
by a sum of two-bond responses. Zero couplings are discarded before
estimating the cardinalities. -/
noncomputable section
namespace FieldGlue.Close
open Finset IsingCover FieldParity.Local Real
open scoped Classical
variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable (G : Graph V E)

def touch (D : Finset V) := univ.filter fun i => G.K i ≠ 0 ∧ i ∉ keep G D
def off (T : Finset E) := onSet G (univ \ T)

omit [Fintype V] in
theorem rem_eq (D : Finset V) (T : Finset E) :
    onSet (off G T) (keep (off G T) D) = off G (T ∪ touch G D) := by
  have he : keep (off G T) D = keep G D := rfl
  rw [he]
  unfold off onSet
  congr 1
  funext e
  by_cases h : G.K e = 0 <;> by_cases ht : e ∈ T <;> by_cases hd : e ∈ keep G D <;>
    simp [h,ht,hd,touch]

omit [Fintype V] [DecidableEq V] in
theorem off_empty : off G ∅ = G := by simp [off,all_on]

theorem pot_off (D : Finset V) (T : Finset E) :
    pot (off G T) D = log (off G (T ∪ touch G D)).Z - log (off G T).Z -
      ∑ v ∈ D, log (cosh (G.h v)) := by
  rw [pot,rem_eq]; rfl

theorem pot_live (D : Finset V) :
    pot G D = log (off G (touch G D)).Z - log G.Z -
      ∑ v ∈ D, log (cosh (G.h v)) := by
  simpa only [off_empty,empty_union] using pot_off G D ∅

theorem impact (hk : ∀ i, 0 ≤ G.K i) {h : ℝ} (hp : 0 ≤ h) (hh : ∀ v, h ≤ G.h v)
    (T U : Finset E) (ht : Disjoint U T) (d : E → E → ℕ)
    (hd : ∀ e ∈ U, ∀ i ∈ T, Apart G (foot G e) (foot G i) (d e i)) :
    let I := log G.Z + log (off G (T ∪ U)).Z - log (off G T).Z - log (off G U).Z
    0 ≤ I ∧ I ≤ ∑ e ∈ U, ∑ i ∈ T, cost h (d e i) := by
  let S := univ \ (T ∪ U)
  have hx : S ∪ T ∪ U = univ := by ext; simp [S]
  have ht' : S ∪ T = univ \ U := by
    ext i
    have hi : i ∈ U → i ∉ T := fun h => disjoint_left.mp ht h
    simp [S]; tauto
  have hu' : S ∪ U = univ \ T := by
    ext i
    have hi : i ∈ U → i ∉ T := fun h => disjoint_left.mp ht h
    simp [S]; tauto
  obtain ⟨ha,hb⟩ := mixed G hk hp hh S T U d hd
  unfold cross at ha hb
  rw [sdiff_eq_self_of_disjoint ht,hx,ht',hu',all_on] at ha hb
  intro I
  unfold I off
  unfold S at ha hb
  constructor <;> linarith only [ha,hb]

theorem wall_bound (hk : ∀ i, 0 ≤ G.K i) {h : ℝ} (hp : 0 ≤ h) (hh : ∀ v, h ≤ G.h v)
    (D : Finset V) (T : Finset E) (ht : Disjoint (touch G D) T) {d : ℕ}
    (hd : ∀ e ∈ touch G D, ∀ i ∈ T, Apart G (foot G e) (foot G i) d) :
    0 ≤ pot (off G T) D - pot G D ∧ pot (off G T) D - pot G D ≤
      (touch G D).card * (T.card * cost h d) := by
  obtain ⟨ha,hb⟩ := impact G hk hp hh T (touch G D) ht (fun _ _ => d) hd
  simp only [sum_const,nsmul_eq_mul] at hb
  rw [pot_off,pot_live G]
  constructor <;> linarith only [ha,hb]

end FieldGlue.Close
#print axioms FieldGlue.Close.rem_eq
#print axioms FieldGlue.Close.off_empty
#print axioms FieldGlue.Close.pot_off
#print axioms FieldGlue.Close.pot_live
#print axioms FieldGlue.Close.impact
#print axioms FieldGlue.Close.wall_bound

