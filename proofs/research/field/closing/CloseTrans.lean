import ZeroRaise

/-! Translation of an arbitrary raised field profile on a periodic box. -/
noncomputable section
namespace FieldParity.Local.Zero
open Finset IsingCover FieldGlue.Box
open scoped Classical Fin.CommRing
variable {t n : ℕ} [NeZero t] [NeZero n]

theorem trans_advance (p a : Pt t n n) (i : Fin 3) :
    advance (0:Plane n n) (p+a) i = advance (0:Plane n n) p i + a := by
  fin_cases i <;> apply Prod.ext <;> simp [advance] <;> abel

theorem raised_shift (κ h d : ℝ) (U : Finset (Pt t n n)) (a : Pt t n n) :
    (raised (lattice t (0 : Plane n n) κ h) (fun _ => d)
      (U.map (Equiv.addRight a).toEmbedding)).Z =
    (raised (lattice t (0 : Plane n n) κ h) (fun _ => d) U).Z := by
  let e : Spin (Pt t n n) ≃ Spin (Pt t n n) :=
    ⟨fun s x => s (x-a),fun s x => s (x+a),
      fun s => funext fun x => congrArg s (add_sub_cancel_right x a),
      fun s => funext fun x => congrArg s (sub_add_cancel x a)⟩
  symm
  apply Fintype.sum_equiv e
  intro s
  rw [Graph.weight,Graph.weight]
  apply congrArg₂ (· * ·)
  · apply Fintype.prod_equiv (Equiv.addRight a)
    intro p
    have hp : (p+a ∈ U.map (Equiv.addRight a).toEmbedding) ↔ p ∈ U :=
      mem_map' (Equiv.addRight a).toEmbedding
    change field (h + if p ∈ U then d else 0) (s p) =
      field (h + if p+a ∈ U.map (Equiv.addRight a).toEmbedding then d else 0) (s (p+a-a))
    simp only [hp,add_sub_cancel_right]
  apply Fintype.prod_equiv (Equiv.prodCongr (Equiv.addRight a) (Equiv.refl (Fin 3)))
  rintro ⟨p,i⟩
  change interaction κ (s p) (s (advance 0 p i)) =
    interaction κ (s (p+a-a)) (s (advance 0 (p+a) i - a))
  rw [trans_advance,add_sub_cancel_right,add_sub_cancel_right]

end FieldParity.Local.Zero
#print axioms FieldParity.Local.Zero.trans_advance
#print axioms FieldParity.Local.Zero.raised_shift
