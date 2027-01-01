import OpeningPhysical
import GlueProbability

/-! A coarse record specifies a subevent of the physical component
event. Its root and set are recovered directly from the ambient state. -/
noncomputable section
namespace Opening
open FieldGlue Finset IsingCover FieldParity
open scoped Classical
variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]

def shape (G : Graph V E) (b : StateOn E) (u : V) :=
  fun x => decide (x ∈ body G b u)

structure Submark (G : Graph V E) (κ : ℝ) (τ : Finset V → ℝ) (u : V)
    (b : StateOn E) (M : Config V E → Prop) where
  W : Type
  A : Type
  [finiteW : Fintype W]
  [finiteA : Fintype A]
  N : Net W A
  S : Split G N
  a : Charge A
  w : W
  anchor : u = S.inside w
  internal : b = extend S a
  connected : connects N a
  closed : sourceless N a
  ratio : τ (body G b u) = S.tau
  coupling : ∀ i, G.K i = κ
  sub : ∀ z, M z → fixed S a z

attribute [instance] Submark.finiteW Submark.finiteA

variable {G : Graph V E} {κ : ℝ} {τ : Finset V → ℝ} {u : V}
    {b : StateOn E} {M : Config V E → Prop}

theorem Submark.set (H : Submark G κ τ u b M) {z} (hz : M z) :
    FieldParity.mark G z (rep G z u) = shape G b u := by
  obtain ⟨d,rfl⟩ := H.sub z hz
  have he : asConfig (V := V) (extend H.S H.a) = H.S.mix H.a (fun _ => none) := by
    funext i
    rcases i with v|e
    · obtain ⟨k,rfl⟩ := H.S.vertices.surjective v
      cases k <;> simp [asConfig,Split.mix]
    rfl
  simp only [H.anchor,H.internal]
  unfold shape
  rw [H.S.marked _ _ _ H.connected,body,he,
    ← H.S.marked _ (fun _ => none) H.w H.connected]
  funext x
  simp [FieldParity.mark,mem_region]

theorem Submark.bound [DecidableEq E] (H : Submark G κ τ u b M)
    (hk : 0 < κ) (hh : ∀ x, 0 ≤ G.h x) :
    event (prob G) M ≤ weight G κ τ u b := by
  have ht := H.ratio
  simp only [H.anchor,H.internal] at ht ⊢
  rw [← fixed_weight H.S H.a H.w H.connected H.closed H.coupling ht]
  apply sum_le_sum
  intro z _
  apply mul_le_mul_of_nonneg_left _ (FieldGlue.nonneg G (fun i => hk.le.trans (H.coupling i).ge) hh z)
  by_cases hz : M z
  · simp [hz,H.sub z hz]
  · simp only [hz,ite_false]
    split <;> simp

end Opening
#print axioms Opening.Submark.set
#print axioms Opening.Submark.bound
