import ZeroPatch
import ZeroDecay
import LocalShell
import OpeningSusceptBulk
noncomputable section
namespace FieldParity.Local.Zero
open Finset IsingCover Real Filter Topology IsingWind.Flat
open scoped Classical
variable {V E : Type} [DecidableEq V]

open FieldGlue.Close
variable [Fintype V] [Fintype E] [DecidableEq E]
variable {G : Graph V E} {κ : ℝ} {R : ℕ} {B : Net V} {x : V}

def incl (S : Finset V) : S ↪ V := ⟨Subtype.val,Subtype.val_injective⟩
def region (B : Net V) (R : ℕ) (x : V) := inner (G:=G) (incl (B R x))

def kernel (G : Graph V E) (B : Net V) (R : ℕ) (x y : V) :=
  avg (onSet G (region (G:=G) B R x)) (pair x y)

structure Chart (G : Graph V E) (κ : ℝ) (B : Net V) (r : ℕ) (x : V) where
  site : (B (r+1) x) ↪ Cubic
  coords : ∀ v, site v ∈ cube (r+1)
  origin : ∀ v, v.val = x → site v = 0
  shell : ∀ v, v.val ∉ B r x → site v ∈ FieldParity.Local.shell r
  iso : Patch G (incl (B (r+1) x)) (fun u v => cubicK κ (site u) (site v))

def test (κ : ℝ) (r : ℕ) (z : Cubic) :=
  momentAt 0 (cubicK κ) (pair z 0) (cube (r+1))

def passes (κ : ℝ) (r : ℕ) := ∑ z ∈ shell r, test κ r z ≤ exp (-1)

theorem to_cube {W : Type} [DecidableEq W] [Fintype W] (hk : 0 ≤ κ)
    {r : ℕ} (e : W ↪ Cubic) (h : ∀ v, e v ∈ cube (r+1)) (u v : W) (he : e u = 0) :
    avg (net 0 (fun i j => cubicK κ (e i) (e j))) (pair u v) ≤ test κ r (e v) := by
  let Λ := cube (r+1)
  let f : W ↪ Λ := ⟨fun i => ⟨e i,h i⟩,
    fun _ _ h => e.injective (congrArg Subtype.val h)⟩
  have hf : (pair u v).map f = pair (f u) (f v) := by
    by_cases h : u = v
    · simp [pair,h]
    rw [pair,ite_eq_right h,pair,ite_eq_right (fun h' => h (f.injective h')),
      map_insert,map_singleton]
  have ht := net_mono f 0 (fun i j => cubicK κ (e i) (e j)) (boxK (cubicK κ) Λ)
    le_rfl (fun i j => cubic_pos hk _ _) (fun i j => rfl) (pair u v)
  rw [hf] at ht
  have h0 : (0:Cubic) ∈ Λ := he ▸ h u
  rw [show f u = ⟨0,h0⟩ from Subtype.ext he] at ht
  exact ht.trans_eq (Suscept.pair_read (κ:=κ) h0 (f v)).symm

omit [Fintype V] in
theorem pair_swap (a b : V) : pair a b = pair b a := by
  by_cases he : a = b
  · rw [he]
  rw [pair,ite_eq_right he,pair,ite_eq_right (Ne.symm he),Finset.pair_comm]

theorem missed (hh : ∀ v, G.h v = 0) (hx : x ∈ B R x) (y : V) (hy : y ∉ B R x) :
    kernel G B R x y = 0 := by
  have h : Suscept.fan G (region (G:=G) B R x) y = ∅ := by
    apply eq_empty_of_forall_notMem
    intro i hi
    obtain ⟨h₁,_,h₂⟩ := (mem_filter.mp hi)
    obtain ⟨_,_,⟨a,ha⟩,⟨b,hb⟩⟩ := mem_filter.mp h₁
    cases h₂ with
    | inl he => exact hy ((show a.val = y from ha.trans he) ▸ a.property)
    | inr he => exact hy ((show b.val = y from hb.trans he) ▸ b.property)
  rw [kernel,pair_swap]
  exact Suscept.vanish G hh h (fun h => hy (h ▸ hx))

end FieldParity.Local.Zero
#print axioms FieldParity.Local.Zero.to_cube
#print axioms FieldParity.Local.Zero.pair_swap
#print axioms FieldParity.Local.Zero.missed
