import ZeroTour
noncomputable section
namespace FieldParity.Local.Zero
open Finset IsingCover Real Filter Topology IsingWind.Flat
open scoped Classical
variable {V E : Type} [DecidableEq V]

variable (G : Graph V E)

def Link (u v : V) := ∃ i, G.K i ≠ 0 ∧
  ((G.src i = u ∧ G.dst i = v) ∨ (G.src i = v ∧ G.dst i = u))

omit [DecidableEq V] in
theorem link_rev {u v : V} (h : Link G u v) : Link G v u := by
  obtain ⟨e,he,ho⟩ := h
  exact ⟨e,he,ho.symm⟩

structure Cover (B N : V → Finset V) (D : ℕ) : Prop where
  self : ∀ u, u ∈ B u
  flip : ∀ u v, v ∈ B u → u ∈ B v
  cap : ∀ u, (B u).card ≤ D
  fan : ∀ u, (N u).card ≤ D
  step : ∀ u v w, v ∈ B u → Link G v w → w ∈ N u ∧ u ∈ N w

variable [Fintype V] [Fintype E] {a : Config V E}

theorem crosses_edge (hm : mass G a ≠ 0) (U : Finset V) {u v : V} {b : Bool}
    (w : G.Walk (Graph.untwisted E) (occupied a) u v b)
    (hd : ¬ (u ∈ U ↔ v ∈ U)) :
    ∃ p ∈ U, ∃ z ∉ U, z ∈ block G a u ∧ Link G p z := by
  induction w with
  | nil => simp at hd
  | edge e he =>
    have hl : Link G (G.src e) (G.dst e) := ⟨_,live G a hm he,Or.inl ⟨rfl,rfl⟩⟩
    by_cases hs : G.src e ∈ U
    · exact ⟨_,hs,_,fun h => hd (iff_of_true hs h),
        (mem_block _ _ _ _).mpr (edge_rep G a (by simpa [occupied] using he)).symm,hl⟩
    have ht : G.dst e ∈ U := by tauto
    exact ⟨_,ht,_,hs,by simp,link_rev G hl⟩
  | rev w ih =>
    obtain ⟨p,hp,z,hz,hb,hl⟩ := ih (fun h => hd h.symm)
    exact ⟨p,hp,z,hz,(mem_block _ _ _ _).mpr
      (((mem_block _ _ _ _).mp hb).trans w.same_root),hl⟩
  | @join u v w _ _ f _ ih ik =>
    by_cases hc : u ∈ U ↔ v ∈ U
    · obtain ⟨p,hp,z,hz,hb,hl⟩ := ik (fun h => hd (hc.trans h))
      exact ⟨p,hp,z,hz,(mem_block _ _ _ _).mpr
        (((mem_block _ _ _ _).mp hb).trans f.same_root.symm),hl⟩
    exact ih hc

end FieldParity.Local.Zero
#print axioms FieldParity.Local.Zero.link_rev
#print axioms FieldParity.Local.Zero.crosses_edge
