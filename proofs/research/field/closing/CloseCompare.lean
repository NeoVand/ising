import CloseBuffer
import CloseBulk

/-! Compare two ambient Hamiltonians through the same detached finite
window. On the bulk side the bound is uniform under exhaustion. -/
noncomputable section
namespace FieldGlue.Close
open Finset Real IsingCover FieldParity.Local IsingWind.Flat Filter Topology
open scoped Classical
variable {κ h : ℝ} {D Λ Ω : Finset Cubic} {d : ℕ}

def shellCost (h : ℝ) (D Λ : Finset Cubic) (d : ℕ) :=
  (incident D).card * ((incident Λ).card * cost h d)

theorem Patch.buffer_card {V W E : Type} [Fintype V] [Fintype W] [Fintype E]
    [DecidableEq V] [DecidableEq W] [DecidableEq E] {G : Graph V E}
    {e : W ↪ V} {k : W → W → ℝ} (P : Patch G e k) (hk : ∀ i, 0 ≤ G.K i)
    (hp : 0 ≤ h) (hh : ∀ v, G.h v = h)
    {A : Finset W} {p : V → ℤ} (hs : Height G p) (hz : ∀ v, v ∉ Set.range e → p v = 0)
    (hd : ∀ u ∈ A, (d:ℤ) + 2 ≤ p (e u)) {X : Finset V} (hx : A.map e = X)
    {a b : ℕ} (ha : (touch G X).card ≤ a) (hb : (wall G e).card ≤ b) :
    0 ≤ pot (net h k) A - pot G X ∧
    pot (net h k) A - pot G X ≤ (a:ℝ) * (b * cost h d) := by
  subst X
  obtain ⟨hl,hr⟩ := P.buffer hk hp hh hs hz hd
  have := cost_pos h d
  exact ⟨hl,hr.trans (mul_le_mul (Nat.cast_le.mpr ha)
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hb) this.le) (by positivity) (by positivity))⟩

theorem compare_inc {U : Type} [DecidableEq U] {D Λ Ω : Finset U} {k : U → U → ℝ}
    {q : U → ℤ} {a b : ℕ} (hk : ∀ i j, 0 ≤ k i j) (hp : 0 ≤ h) (hL : Λ ⊆ Ω)
    (hi : Patch (boxNet h k Ω) (inc hL) (boxK k Λ))
    (hs : Height (boxNet h k Ω) (fun v => q v.val))
    (hz : ∀ v : Ω, v ∉ Set.range (inc hL) → q v.val = 0)
    (hd : ∀ v ∈ D, (d:ℤ)+2 ≤ q v) (hx : D ⊆ Λ)
    (ha : (touch (boxNet h k Ω) (D.subtype (· ∈ Ω))).card ≤ a)
    (hb : (wall (boxNet h k Ω) (inc hL)).card ≤ b) :
    let Y := pot (boxNet h k Λ) (D.subtype (· ∈ Λ))
    let Z := pot (boxNet h k Ω) (D.subtype (· ∈ Ω))
    0 ≤ Y - Z ∧ Y - Z ≤ a * (b * cost h d) := by
  exact hi.buffer_card (A:=D.subtype (· ∈ Λ)) (d:=d) (p:=fun v => q v.val)
    (fun i => hk i.1.val i.2.val) hp (fun _ => rfl) hs hz (fun v hu => hd v.val (mem_subtype.mp hu))
    (inc_sub hx hL) ha hb

theorem Buffer.finite (B : Buffer D Λ d) (hk : 0 ≤ κ) (hp : 0 ≤ h) (hL : Λ ⊆ Ω) :
    0 ≤ FAt κ h D Λ - FAt κ h D Ω ∧ FAt κ h D Λ - FAt κ h D Ω ≤ shellCost h D Λ d := by
  exact compare_inc (cubic_pos hk) hp hL (patch_inc hL κ h) (lifted_height B.lip Ω κ h)
    (fun v hv => B.zero _ (mt (inc_range hL v).mpr hv)) B.high B.subset
    (touch_count κ h D Ω) (wall_count κ h hL)

theorem Buffer.limit (B : Buffer D Λ d) (hk : 0 ≤ κ) (hp : 0 ≤ h) :
    0 ≤ FAt κ h D Λ - F κ h D ∧ FAt κ h D Λ - F κ h D ≤ shellCost h D Λ d := by
  apply isClosed_Icc.mem_of_tendsto ((FAt_limit hk hp D).const_sub _)
  filter_upwards [eventually_ge_atTop Λ] with Ω hL
  exact B.finite hk hp hL

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable {G : Graph V E} {e : Λ ↪ V}

def torusCost (G : Graph V E) (h : ℝ) (e : Λ ↪ V) (D : Finset Cubic) (d : ℕ) :=
  (touch G ((D.subtype (· ∈ Λ)).map e)).card * ((wall G e).card * cost h d)

theorem compare_window (P : Patch G e (boxK (cubicK κ) Λ)) (B : Buffer D Λ d)
    (hk : 0 ≤ κ) (hp : 0 ≤ h) (hg : ∀ i, 0 ≤ G.K i) (hh : ∀ v, G.h v = h)
    {p : V → ℤ} (hs : Height G p) (hz : ∀ v, v ∉ Set.range e → p v = 0)
    (hd : ∀ u : Λ, u.val ∈ D → (d:ℤ) + 2 ≤ p (e u)) :
    |pot G ((D.subtype (· ∈ Λ)).map e) - F κ h D| ≤
      max (shellCost h D Λ d) (torusCost G h e D d) := by
  have hm : 0 ≤ FAt κ h D Λ - pot G ((D.subtype (· ∈ Λ)).map e) ∧
      FAt κ h D Λ - pot G ((D.subtype (· ∈ Λ)).map e) ≤ torusCost G h e D d :=
    P.buffer hg hp hh hs hz (fun u hu => hd u (mem_subtype.mp hu))
  have hb := B.limit hk hp
  rw [abs_le]
  exact ⟨by linarith only [hb.1,hm.2,le_max_right (shellCost h D Λ d) (torusCost G h e D d)],
    by linarith only [hb.2,hm.1,le_max_left (shellCost h D Λ d) (torusCost G h e D d)]⟩

end FieldGlue.Close
#print axioms FieldGlue.Close.Patch.buffer_card
#print axioms FieldGlue.Close.compare_inc
#print axioms FieldGlue.Close.Buffer.finite
#print axioms FieldGlue.Close.Buffer.limit
#print axioms FieldGlue.Close.compare_window

