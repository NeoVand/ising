import ZeroRaise

/-! A finite supermodular function admits a simultaneous additive
upper bound exact at the whole set. Averaging this bound over
translations proves the supermodular form of Shearer's inequality. -/
noncomputable section
namespace FieldParity.Local.Zero
open Finset IsingCover Real Filter Topology IsingWind.Flat TilePressure
open scoped Classical
variable {κ h b : ℝ}
variable {V E : Type} [DecidableEq V]

/-- Monotone one-point increments on nested finite sets. -/
def rising (F : Finset V → ℝ) :=
  ∀ ⦃S T : Finset V⦄, S ⊆ T → ∀ ⦃x : V⦄, x ∉ T →
    F (insert x S) - F S ≤ F (insert x T) - F T

theorem rising.greedy {F : Finset V → ℝ} (hf : rising F) (T : Finset V) :
    ∃ g : V → ℝ, (∑ x ∈ T, g x) = F T - F ∅ ∧
      ∀ U ⊆ T, F U - F ∅ ≤ ∑ x ∈ U, g x := by
  induction T using Finset.induction_on with
  | empty =>
    refine ⟨fun _ => 0,by simp,?_⟩
    intro U hu
    rw [subset_empty.mp hu]
    simp
  | @insert x T hx ih =>
    obtain ⟨g,hg,hu⟩ := ih
    let f (v : V) := if v = x then F (insert x T) - F T else g v
    have same (S : Finset V) (hs : S ⊆ T) : (∑ v ∈ S, f v) = ∑ v ∈ S, g v := by
      apply sum_congr rfl
      intro v hv
      exact ite_eq_right (show v ≠ x from fun e => hx (e ▸ hs hv))
    have step (S : Finset V) (hs : S ⊆ T) :
        (∑ v ∈ insert x S, f v) = F (insert x T) - F T + ∑ v ∈ S, g v := by
      rw [Finset.sum_insert (fun h => hx (hs h)),same S hs]
      simp [f]
    refine ⟨f,?_,?_⟩
    · rw [step T (Subset.refl _),hg]
      ring
    intro U hU
    by_cases he : x ∈ U
    · have hs : U.erase x ⊆ T := by
        intro v hv
        obtain ⟨hn,hm⟩ := mem_erase.mp hv
        exact (mem_insert.mp (hU hm)).resolve_left hn
      have hl := hf hs hx
      have ha := step _ hs
      rw [insert_erase he] at hl ha
      rw [ha]
      linarith only [hl,hu _ hs]
    have hs : U ⊆ T := by
      intro v hv
      exact (mem_insert.mp (hU hv)).resolve_left (fun h => he (h ▸ hv))
    rw [same _ hs]
    exact hu _ hs

variable [Fintype V] [AddGroup V]

theorem rising.translate {F : Finset V → ℝ} (hf : rising F)
    (U : Finset V) (hi : ∀ a : V, F (U.map (Equiv.addRight a).toEmbedding) = F U) :
    Fintype.card V * (F U - F ∅) ≤ U.card * (F univ - F ∅) := by
  obtain ⟨g,hg,hu⟩ := hf.greedy univ
  have h (a : V) : F U - F ∅ ≤ ∑ x ∈ U, g (x+a) := by
    have hs := hu (U.map (Equiv.addRight a).toEmbedding) (subset_univ _)
    rw [hi a,sum_map] at hs
    exact hs
  have hl (x : V) : (∑ a, g (x+a)) = F univ - F ∅ :=
    (Fintype.sum_equiv (Equiv.addLeft x) (fun a => g (x+a)) g (fun _ => rfl)).trans hg
  have hs := sum_le_sum (s:=univ) (fun a _ => h a)
  rw [sum_const,card_univ,nsmul_eq_mul,sum_comm] at hs
  simp_rw [hl,sum_const,nsmul_eq_mul] at hs
  exact hs

end FieldParity.Local.Zero
#print axioms FieldParity.Local.Zero.rising.greedy
#print axioms FieldParity.Local.Zero.rising.translate
