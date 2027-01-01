import ConeExterior

/-! Canonical extraction at a marked site in the full two-replica
configuration. Recovery determines both the occupied component and
the exterior. -/
noncomputable section
open Finset IsingCover FieldParity FieldParity.Local
open scoped Classical
namespace ConeMass
variable {V E : Type} {G : Graph V E}
  {x : Mark V E} {y z : Config V E} {M D : Finset V} {u v : V}

def fromConfig (z : Config V E) (e : E) := z (.inr e) ≠ none

theorem path_rep : rep G z u = rep G z v ↔ Path G (fromConfig z) u v := by
  constructor
  · intro h
    obtain ⟨b,hp⟩ := (rep_eq G z u v).mp h
    clear h
    induction hp with
    | nil => exact .refl _
    | edge e h => exact .step e (by simpa [FieldParity.occupied,fromConfig] using h)
    | rev _ ih => exact ih.symm
    | join _ _ h₁ h₂ => exact h₁.trans h₂
  intro h
  induction h with
  | refl => rfl
  | step e he => exact edge_rep G z he
  | symm _ ih => exact ih.symm
  | trans _ _ h₁ h₂ => exact h₁.trans h₂

def internalMark (G : Graph V E) (D : Finset V) (z : Config V E) : Mark V E :=
  (D,fun e => if masked G D e then z (.inr e) else none)
def externalConfig (G : Graph V E) (D : Finset V) (z : Config V E) : Config V E :=
  Sum.elim (fun v => z (.inl v)) (fun e => if masked G D e then none else z (.inr e))

theorem rebuild (G : Graph V E) (D : Finset V) (z : Config V E) :
    plug G (internalMark G D z) (externalConfig G D z) = z := by
  funext i
  rcases i with v|e
  · rfl
  by_cases h : masked G D e <;> simp [plug,internalMark,externalConfig,h]

variable [Fintype V] [DecidableEq V]

theorem closed_block (G : Graph V E) {u : V} (z : Config V E) {e : E}
    (he : fromConfig z e) :
    G.src e ∈ block G z u ↔ G.dst e ∈ block G z u := by
  simp only [mem_block,edge_rep G z he]

theorem internal_connected (h : Path G (fromConfig z) v u) (w : V)
    (hv : v ∈ block G z w) :
    Path G (occupied (internalMark G (block G z w) z).2) v u := by
  induction h with
  | refl => exact .refl _
  | step e he =>
    have hm : masked G (block G z w) e := by simp [masked,hv]
    exact .step _ (by simpa [internalMark,occupied,hm,fromConfig] using he)
  | symm hp ih =>
    have he := hp.iff (fun v => v ∈ block G z w) (fun e h => closed_block G z h)
    exact (ih (he.mpr hv)).symm
  | trans hp _ ih hj =>
    have he := hp.iff (fun v => v ∈ block G z w) (fun e h => closed_block G z h)
    exact (ih hv).trans (hj (he.mp hv))

theorem external_off (hf : Free G z (rep G z u)) :
    off G (block G z u) (externalConfig G (block G z u) z) :=
  ⟨fun v hv => hf _ ((mem_block _ _ _ _).mp hv),fun e he => by simp [externalConfig,he]⟩

variable [Fintype E]

theorem block_plug (hx : Valid G M x) (hu : u ∈ x.1) (y : Config V E) :
    block G (plug G x y) u = x.1 := by
  ext v
  rw [mem_block,path_rep]
  constructor
  · intro h
    apply (h.iff (fun w => w ∈ x.1) ?_).mpr hu
    intro e he
    by_cases hm : masked G x.1 e
    · have ho : occupied x.2 e := by simpa [plug,fromConfig,occupied,hm] using he
      exact iff_of_true (hx.contained _ ho).1 (hx.contained _ ho).2
    simp only [masked,decide_eq_true_eq,not_or] at hm
    exact iff_of_false hm.1 hm.2
  intro hv
  apply (hx.connected _ hv _ hu).mono
  intro e he
  have hm : masked G x.1 e := by simp [masked,(hx.contained _ he).1]
  simpa [plug,fromConfig,occupied,hm] using he

theorem free_plug (hx : Valid G M x) (hy : off G x.1 y) (hu : u ∈ x.1) :
    Free G (plug G x y) (rep G (plug G x y) u) := by
  intro v hv
  have he := (mem_block G _ u v).mpr hv
  rw [block_plug hx hu] at he
  exact hy.1 v he

theorem unglue (hx : Valid G M x) (hy : off G x.1 y) (hu : u ∈ x.1) :
    let z := plug G x y
    let D := block G z u
    (internalMark G D z, externalConfig G D z) = (x,y) := by
  dsimp only
  rw [block_plug hx hu]
  apply Prod.ext
  · refine Prod.ext rfl ?_
    funext e
    by_cases hm : masked G x.1 e
    · simp [plug,internalMark,hm]
    have he : x.2 e = none := by
      by_contra hn
      exact hm (by simp [masked,(hx.contained e hn).1])
    simp [internalMark,hm,he]
  funext i
  rcases i with v|e
  · rfl
  by_cases hm : masked G x.1 e
  · simp [externalConfig,hm,hy.2 e hm]
  simp [externalConfig,hm,plug]

end ConeMass
#print axioms ConeMass.path_rep
#print axioms ConeMass.block_plug
#print axioms ConeMass.unglue
