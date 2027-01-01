import ZeroExplore
import ZeroSparse
noncomputable section
namespace FieldParity.Local.Zero
open Finset IsingCover Real Filter Topology IsingWind.Flat
open scoped Classical
variable {V E : Type} [DecidableEq V]

variable {B N : V → Finset V} {D : ℕ} (G : Graph V E)
variable [Fintype V] [Fintype E]

theorem extract (hc : Cover G B N D) {a : Config V E} (hm : mass G a ≠ 0)
    (x : V) (k : ℕ) (hs : k*D < (block G a x).card) :
    ∃ S ⊆ block G a x, S.card = k+1 ∧ Sparse B S ∧ Track N x (2*k) S := by
  induction k with
  | zero =>
    exact ⟨{x},singleton_subset_iff.mpr (by simp),rfl,by simp [Sparse],Track.stop x⟩
  | succ k ih =>
    obtain ⟨S,hS,hn,hsep,ht⟩ := ih (by rw [Nat.succ_mul] at hs; omega)
    let U := S.biUnion B
    have hu : U.card ≤ (k+1)*D := by
      refine card_biUnion_le.trans ?_
      refine le_trans (sum_le_sum (fun i _ => hc.cap i)) ?_
      simp [hn]
    have hx : x ∈ U := mem_biUnion.mpr ⟨x,ht.start,hc.self x⟩
    obtain ⟨y,hy,ho⟩ := not_subset.mp (show ¬block G a x ⊆ U from
      fun h => hs.not_ge ((card_le_card h).trans hu))
    obtain ⟨b,w⟩ := (rep_eq G a x y).mp ((mem_block _ _ _ _).mp hy).symm
    obtain ⟨p,hp,z,hz,hb,hl⟩ := crosses_edge G hm U w (fun h => ho (h.mp hx))
    obtain ⟨v,hv,hpv⟩ := mem_biUnion.mp hp
    obtain ⟨hf,hr⟩ := hc.step v p z hpv hl
    have he (i) (hi : i ∈ S) : z ∉ B i :=
      fun h => hz (mem_biUnion.mpr ⟨_,hi,h⟩)
    refine ⟨insert z S,insert_subset hb hS,?_,?_,?_⟩
    · rw [card_insert_of_notMem (fun h => he z h (hc.self _)),hn]
    · intro i hi j hj hij
      rcases mem_insert.mp hi with rfl|hi₀ <;> rcases mem_insert.mp hj with rfl|hj₀
      · exact absurd rfl hij
      · exact fun h => he j hj₀ (hc.flip _ _ h)
      · exact he i hi₀
      exact hsep i hi₀ j hj₀ hij
    rw [Nat.mul_succ]
    exact ht.branch hv hf hr

end FieldParity.Local.Zero
#print axioms FieldParity.Local.Zero.extract
