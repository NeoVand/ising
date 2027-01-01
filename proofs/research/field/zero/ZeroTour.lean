import GlueSwitchZero
noncomputable section
namespace FieldParity.Local.Zero
open Finset IsingCover Real Filter Topology IsingWind.Flat
open scoped Classical
variable {V E : Type} [DecidableEq V]

/-- A walk records its start and the set of sites visited, including the endpoint. -/
inductive Track (N : V → Finset V) : V → ℕ → Finset V → Prop
  | stop (x) : Track N x 0 {x}
  | cons {x y n S} : y ∈ N x → Track N y n S → Track N x (n+1) (insert x S)

variable {N : V → Finset V} {x y z : V} {n D : ℕ} {S : Finset V}

theorem Track.start (h : Track N x n S) : x ∈ S := by
  cases h <;> simp

theorem Track.branch (h : Track N x n S) (hy : y ∈ S) (hf : z ∈ N y) (hb : y ∈ N z) :
    Track N x (n+2) (insert z S) := by
  induction h with
  | stop v =>
    obtain rfl := mem_singleton.mp hy
    simpa [insert_comm y z] using Track.cons hf (Track.cons hb (Track.stop y))
  | @cons v w k T hw ht ih =>
    rcases mem_insert.mp hy with rfl|hy
    · have h := Track.cons hf (Track.cons hb (Track.cons hw ht))
      rw [insert_comm y z,insert_idem] at h
      exact h
    rw [insert_comm]
    exact Track.cons hw (ih hy)

def tours (N : V → Finset V) (x : V) : ℕ → Finset (Finset V)
  | 0 => {{x}}
  | n+1 => (N x).biUnion fun y => (tours N y n).image (insert x)

theorem Track.mem (h : Track N x n S) : S ∈ tours N x n := by
  induction h with
  | stop => simp [tours]
  | cons hy _ ih =>
    rw [tours]
    exact mem_biUnion.mpr ⟨_,hy,mem_image_of_mem _ ih⟩

theorem tours_count (hd : ∀ x, (N x).card ≤ D) (x : V) (n : ℕ) :
    (tours N x n).card ≤ D^n := by
  induction n generalizing x with
  | zero => simp [tours]
  | succ n ih =>
    rw [tours,pow_succ',← smul_eq_mul]
    refine card_biUnion_le.trans (le_trans (sum_le_sum (g:=fun _ => D^n)
      (fun y _ => card_image_le.trans (ih y))) ?_)
    rw [sum_const]
    exact Nat.mul_le_mul_right _ (hd _)

end FieldParity.Local.Zero
#print axioms FieldParity.Local.Zero.Track.branch
#print axioms FieldParity.Local.Zero.Track.mem
#print axioms FieldParity.Local.Zero.tours_count
