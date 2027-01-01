import ParityCluster
noncomputable section
namespace FieldParity
open IsingCover IsingCover.Graph
open scoped Classical

variable {V E : Type*} (G : Graph V E) (a : Config V E)

theorem rep_rep (v : V) : rep G a (rep G a v) = rep G a v := by
  apply (rep_eq G a _ _).mpr
  exact G.root_path (untwisted E) (occupied a) v

def Roots (r : V) := rep G a r = r ∧ Free G a r

def readLabel (t : {x // Valid G a x}) (r : {r // Roots G a r}) := t.val r.val

def writeLabel (y : {r // Roots G a r} → Bool) (v : V) : Bool :=
  if h : Roots G a (rep G a v) then y ⟨_,h⟩ else false

theorem valid_write (y : {r // Roots G a r} → Bool) : Valid G a (writeLabel G a y) := by
  rintro (v|e) h
  · change writeLabel G a y v = false
    exact dite_eq_right (fun hr => h (hr.2 v rfl))
  · change writeLabel G a y (G.src e) = writeLabel G a y (G.dst e)
    simp only [writeLabel,edge_rep G a h]

def labelEquiv : {t // Valid G a t} ≃ ({r // Roots G a r} → Bool) where
  toFun := readLabel G a
  invFun y := ⟨_,valid_write G a y⟩
  left_inv t := by
    apply Subtype.ext
    funext v
    change writeLabel G a (readLabel G a t) v = t.val v
    unfold writeLabel
    split_ifs with h
    · exact constant_label G a t.property v
    · contrapose! h
      refine ⟨rep_rep G a v, free_label G a t.property ?_⟩
      rw [constant_label G a t.property]
      cases hv : t.val v <;> simp_all
  right_inv y := by
    funext r
    change writeLabel G a y r.val = y r
    simp [writeLabel,r.property.1,r.property]

variable [Fintype V] [Fintype E] [DecidableEq V]

theorem count_labels :
    ∑ t, gate G a t = (2:ℝ) ^ Fintype.card {r // Roots G a r} := by
  have he (t : Spin V) : gate G a t = if Valid G a t then 1 else 0 := by
    split_ifs with h
    · exact valid_gate G a h
    · exact gate_zero G a h
  simp_rw [he]
  rw [Finset.sum_boole,← Fintype.card_subtype,Fintype.card_congr (labelEquiv G a),
    Fintype.card_fun,Fintype.card_bool]
  simp

/-- Relative to the spin average on both replicas. -/
theorem component_weight :
    mass G a / ((2:ℝ)^Fintype.card V)^2 =
    coeff G a * 2^Fintype.card {r // Roots G a r} / 2^Fintype.card V := by
  unfold mass
  rw [count_labels]
  simp only [Spin,Fintype.card_fun,Fintype.card_bool,Nat.cast_pow,Nat.cast_ofNat]
  field_simp
end FieldParity
#print axioms FieldParity.labelEquiv
#print axioms FieldParity.count_labels
#print axioms FieldParity.component_weight
