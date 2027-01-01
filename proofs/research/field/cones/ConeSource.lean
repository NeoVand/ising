import ConeTrace

/-! Restricting the parity equation to the marked component and
recovering the exterior parity from the full configuration. -/
noncomputable section
open Finset IsingCover FieldParity FieldParity.Local
open scoped Classical
namespace ConeMass
variable {V E : Type} {G : Graph V E}
  {x : Mark V E} {y z : Config V E} {M D : Finset V} {u v : V}

theorem source_sq (M : Finset V) (s : Spin V) : source M s * source M s = 1 := by
  unfold source
  rw [←prod_mul_distrib]
  apply prod_eq_one
  intro i _
  cases s i <;> simp [ε]

variable [Fintype V] [DecidableEq V] [Fintype E]

omit [DecidableEq V] in
theorem parity_iff :
    Parity G z (source M) ↔ ∀ s, boundary G z s = source M s := by
  constructor
  · intro hp s
    exact calc
      _ = _ * (source M s * source M s) := by rw [source_sq,mul_one]
      _ = source M s := by rw [←mul_assoc,hp s,one_mul]
  intro h s
  rw [h s,source_sq]

def insideSpin (D : Finset V) (s : Spin V) : Spin V := fun v => if v ∈ D then s v else false

theorem restricted (hf : Free G z (rep G z u)) (s : Spin V) :
    boundary G z (insideSpin (block G z u) s) =
      condition G (internalMark G (block G z u) z).2 s := by
  rw [boundary,Fintype.prod_sum_type]
  have ht : (∏ v : V, phase (z (.inl v)) (xor (left G (insideSpin (block G z u) s)
      (.inl v)) (right G (insideSpin (block G z u) s) (.inl v)))) = 1 := by
    apply prod_eq_one
    intro v _
    by_cases hv : v ∈ block G z u
    · simp [hf v ((mem_block _ _ _ _).mp hv),phase]
    simp [left,right,insideSpin,hv,phase,ε]
  rw [ht,one_mul]
  apply prod_congr rfl
  intro e _
  by_cases he : fromConfig z e
  · have hc : G.src e ∈ block G z u ↔ G.dst e ∈ block G z u := closed_block G z he
    by_cases hs : G.src e ∈ block G z u
    · simp [left,right,insideSpin,-mem_block,hs,hc.mp hs,internalMark,masked,edgeBit]
    have hd := mt hc.mpr hs
    simp [left,right,insideSpin,-mem_block,hs,hd,internalMark,masked,phase,ε]
  have he' : z (.inr e) = none := not_not.mp he
  simp [internalMark,he',phase]

def event (G : Graph V E) (M : Finset V) (u : V) (z : Config V E) :=
  Parity G z (source M) ∧ Free G z (rep G z u) ∧ M ⊆ block G z u

theorem internal_valid (hz : event G M u z) : Valid G M (internalMark G (block G z u) z) := by
  obtain ⟨hp,hf,hm⟩ := hz
  refine ⟨hm,?_,?_,?_⟩
  · intro e he
    by_cases ht : masked G (block G z u) e
    · have h : fromConfig z e := by simpa [fromConfig,occupied,internalMark,ht] using he
      have hc : G.src e ∈ block G z u ↔ G.dst e ∈ block G z u := closed_block _ _ h
      simp only [masked,decide_eq_true_eq] at ht
      exact ht.elim (fun h => ⟨h,hc.mp h⟩) (fun h => ⟨hc.mpr h,h⟩)
    simp [occupied,internalMark,ht] at he
  · intro v hv w hw
    have hv' := (mem_block G z u v).mp hv
    have hw' := (mem_block G z u w).mp hw
    exact internal_connected (path_rep.mp (hv'.trans hw'.symm)) u hv
  intro s
  rw [←restricted hf,(parity_iff.mp hp)]
  apply prod_congr rfl
  intro i hi
  simp [insideSpin,hm hi]

theorem external_empty (hz : event G M u z) :
    FieldParity.Empty G (externalConfig G (block G z u) z) := by
  intro s
  have he := boundary_plug (internal_valid hz) (external_off hz.2.1) s
  rw [rebuild,parity_iff.mp hz.1] at he
  have h := congrArg (source M s * ·) he
  simpa only [←mul_assoc,source_sq,one_mul] using h.symm

theorem event_plug (hx : Valid G M x) (hu : u ∈ x.1)
    (hy : off G x.1 y) (he : FieldParity.Empty G y) :
    event G M u (plug G x y) := by
  refine ⟨parity_iff.mpr (fun s => ?_),free_plug hx hy hu,?_⟩
  · rw [boundary_plug hx hy,he s,mul_one]
  rw [block_plug hx hu]
  exact hx.marks

end ConeMass
#print axioms ConeMass.internal_valid
#print axioms ConeMass.external_empty
#print axioms ConeMass.event_plug
