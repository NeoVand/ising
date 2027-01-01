import ZeroDecay
import LocalCube
noncomputable section
namespace FieldParity.Local.Zero
open Finset IsingCover Real Filter Topology IsingWind.Flat
open scoped Classical
variable {V E : Type} [DecidableEq V]

open TilePressure
/-- Partial displacement relation covers punctured free sets and periodic
images. Several displacement vectors may reach the same vertex. -/
structure World (G : Graph V E) (κ : ℝ) where
  go : V → V → Cubic → Prop
  zero : ∀ x, go x x 0
  rev : ∀ {x y u}, go x y u → go y x (-u)
  add : ∀ {x y z u v}, go x y u → go y z v → go x z (u+v)
  unique : ∀ {x y z u}, go x y u → go x z u → y = z
  live : ∀ i, G.K i ≠ 0 → G.K i = κ ∧ ∃ j, go (G.src i) (G.dst i) (axis j)
  edges : ∀ x y j, κ ≠ 0 → go x y (axis j) →
    ∃! i, G.K i ≠ 0 ∧ G.src i = x ∧ G.dst i = y

namespace World
variable {G : Graph V E} {κ : ℝ} (P : World G κ)

def clear (R : ℕ) := ∀ {x y u v}, u ∈ cube R → v ∈ cube R →
  P.go x y u → P.go x y v → u = v

lemma origin (r : ℕ) : (0:Cubic) ∈ cube r := by simp [cube_mem,radius]
lemma unit (j : Fin 3) : axis j ∈ cube 1 := by
  fin_cases j <;> norm_num [cube_mem,radius,axis]
lemma sub {s r : ℕ} (h : s ≤ r) : cube s ⊆ cube r := by
  intro v hv
  rw [cube_mem] at hv ⊢
  omega
lemma minus {r : ℕ} {v : Cubic} (hv : v ∈ cube r) : -v ∈ cube r := by
  simpa [cube_mem,radius] using hv
lemma plus {r s : ℕ} {v u : Cubic} (hv : v ∈ cube r) (hu : u ∈ cube s) :
    v+u ∈ cube (r+s) := by
  have a := Finset.mem_Icc.mp hv
  have b := Finset.mem_Icc.mp hu
  apply Finset.mem_Icc.mpr
  constructor
  · intro i
    change -((↑(r+s)):ℤ) ≤ v i + u i
    rw [Nat.cast_add,neg_add]
    exact add_le_add (a.1 i) (b.1 i)
  · intro i
    simpa [Pi.add_apply] using add_le_add (a.2 i) (b.2 i)

variable [Fintype V]

def balls : Net V := fun r x => univ.filter fun y => ∃ u ∈ cube r, P.go x y u

omit [DecidableEq V] in
theorem inside {x y : V} {r : ℕ} : y ∈ P.balls r x ↔ ∃ u ∈ cube r, P.go x y u :=
  by simp [balls]

omit [DecidableEq V] in
theorem cap (x : V) (r : ℕ) : (P.balls r x).card ≤ bound r := by
  let f := fun y : P.balls r x => ((P.inside.mp y.property).choose)
  have hf (y : P.balls r x) := (P.inside.mp y.property).choose_spec
  suffices (univ : Finset (P.balls r x)).card ≤ (cube r).card by
    simpa [cube_card,bound] using this
  apply card_le_card_of_injOn f
  · exact fun y _ => (hf y).1
  intro i _ j _ he
  have hu : P.go x i.val (f i) := (hf i).2
  rw [he] at hu
  exact Subtype.ext (P.unique hu (hf j).2)

omit [DecidableEq V] in
theorem growth : Growth G P.balls := by
  have hm (x : V) (r s : ℕ) (h : r ≤ s) : P.balls r x ⊆ P.balls s x := by
    intro y hy
    obtain ⟨u,hu,he⟩ := P.inside.mp hy
    exact P.inside.mpr ⟨u,sub h hu,he⟩
  have hr (x y : V) (r : ℕ) (h : y ∈ P.balls r x) : x ∈ P.balls r y := by
    obtain ⟨u,hu,he⟩ := P.inside.mp h
    exact P.inside.mpr ⟨_,minus hu,P.rev he⟩
  have ha {x y z : V} {r s : ℕ} (h : y ∈ P.balls r x) (i : z ∈ P.balls s y) :
      z ∈ P.balls (r+s) x := by
    obtain ⟨u,hu,he⟩ := P.inside.mp h
    obtain ⟨v,hv,hf⟩ := P.inside.mp i
    exact P.inside.mpr ⟨_,plus hu hv,P.add he hf⟩
  refine ⟨hm,ha,fun r => ⟨fun x => P.inside.mpr ⟨_,origin r,P.zero x⟩,
    fun x y => hr x y r,fun x => (card_le_card (hm x r _ r.le_succ)).trans (P.cap _ _),
    fun x => P.cap _ _,?_⟩⟩
  intro x y z hy hz
  suffices z ∈ P.balls 1 y from ⟨ha hy this,hr _ _ _ (ha hy this)⟩
  obtain ⟨i,hk,hi⟩ := hz
  obtain ⟨_,j,hj⟩ := P.live i hk
  rcases hi with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact P.inside.mpr ⟨_,unit j,hj⟩
  exact P.inside.mpr ⟨_,minus (unit j),P.rev hj⟩

end World

end FieldParity.Local.Zero
#print axioms FieldParity.Local.Zero.World.plus
#print axioms FieldParity.Local.Zero.World.cap
#print axioms FieldParity.Local.Zero.World.growth
