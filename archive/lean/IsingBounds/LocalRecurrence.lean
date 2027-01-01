import IsingBounds.LocalDefs
import IsingBounds.NewtonDefs

/-!
# Local formal expectations

The single-spin expansion removes one coordinate from a test function at
the cost of a correction starting one order later. The correction needs
at most one additional shell of lattice sites.
-/

noncomputable section
open Finset PowerSeries
namespace IsingBounds.Local

private def toggle {V : Type} [DecidableEq V] (v : V) (S : Finset V) : Finset V :=
  if v ∈ S then S.erase v else insert v S

private theorem toggle_inv {V : Type} [DecidableEq V] (v : V) (S : Finset V) :
    toggle v (toggle v S) = S := by
  by_cases hv : v ∈ S
  · simp [toggle, hv, insert_erase hv]
  · simp [toggle, hv, erase_insert hv]

/-- Reindexing by a single spin flip, before taking any coefficients. -/
theorem expect_split (b : Box) (v : Fin b.size)
    (f g j : Finset (Fin b.size) → ℝ)
    (h0 : ∀ S, v ∉ S → f S = g S)
    (h1 : ∀ S, v ∈ S → j S = 0)
    (hins : ∀ S, v ∉ S →
      b.activity (insert v S) * (f (insert v S) - g (insert v S)) = b.activity S * j S) :
    b.expect f = b.expect g + X * b.expect j := by
  have hw : b.weighted f - b.weighted g = X * b.weighted j := by
    unfold Box.weighted
    rw [← sum_sub_distrib, mul_sum]
    symm
    refine sum_nbij' (toggle v) (toggle v) (fun _ _ => mem_univ _) (fun _ _ => mem_univ _)
      (fun S _ => toggle_inv v S) (fun S _ => toggle_inv v S) ?_
    intro S _
    by_cases h : v ∈ S
    · rw [h1 S h, toggle, ite_eq_left h, h0 (S.erase v) (notMem_erase _ _)]
      simp
    · rw [toggle, ite_eq_right h, ← sub_mul, ← map_sub, ← mul_sub, hins S h,
        card_insert_of_notMem h, pow_succ]
      ring
  unfold Box.expect
  rw [show b.weighted f = b.weighted g + X * b.weighted j from
    (sub_eq_iff_eq_add.mp hw).trans (add_comm _ _), add_mul, mul_assoc]

/-- A function of the spin pattern only uses coordinates in T. -/
def Supported (T : Finset Site) (F : Pattern → ℝ) : Prop :=
  ∀ σ τ, (∀ y ∈ T, σ y = τ y) → F σ = F τ

/-- An injective labeling on T together with the required activity ratios. -/
def Chart (u : ℝ) (b : Box) (π : Site → Fin b.size) (T : Finset Site) : Prop :=
  Set.InjOn π ↑T ∧ ∀ x ∈ T, ∀ S : Finset (Fin b.size), π x ∉ S →
    b.activity (insert (π x) S) = b.activity S * cost u x (observe π S)

theorem Chart.restrict {u : ℝ} {b : Box} {π : Site → Fin b.size} {T U : Finset Site}
    (h : Chart u b π U) (ht : T ⊆ U) : Chart u b π T :=
  ⟨h.1.mono (fun _ hx => ht hx), fun x hx => h.2 x (ht hx)⟩

def setUp (x : Site) (F : Pattern → ℝ) : Pattern → ℝ :=
  fun σ => F (Function.update σ x false)

def correction (u : ℝ) (x : Site) (F : Pattern → ℝ) : Pattern → ℝ :=
  fun σ => if σ x then 0 else cost u x σ *
    (F (Function.update σ x true) - F (Function.update σ x false))

/-- The insertion identity for a test function supported inside a chart. -/
theorem chart_split (u : ℝ) (b : Box) (π : Site → Fin b.size) (T : Finset Site)
    (x : Site) (hx : x ∈ T) (F : Pattern → ℝ) (hF : Supported T F)
    (h : Chart u b π T) :
    b.expect (F ∘ observe π) =
      b.expect (setUp x F ∘ observe π) + X * b.expect (correction u x F ∘ observe π) := by
  apply expect_split b (π x)
  · intro S hS
    have hz : (observe π S) x = false := by simp [observe, hS]
    simp only [Function.comp_apply, setUp, ← hz, Function.update_eq_self]
  · intro S hS
    simp [correction, observe, hS]
  · intro S hS
    have hne (y : Site) (hy : y ∈ T) (hne : y ≠ x) : π y ≠ π x :=
      fun he => hne (h.1 hy hx he)
    have hinc : F (observe π (insert (π x) S)) =
        F (Function.update (observe π S) x true) := by
      apply hF
      intro y hy
      by_cases hxy : y = x
      · subst y; simp [observe]
      · rw [Function.update_of_ne hxy]
        simp [observe, hne y hy hxy]
    have hexc : F (Function.update (observe π (insert (π x) S)) x false) =
        F (Function.update (observe π S) x false) := by
      apply hF
      intro y hy
      by_cases hxy : y = x
      · subst y; simp
      · rw [Function.update_of_ne hxy, Function.update_of_ne hxy]
        simp [observe, hne y hy hxy]
    have hz : observe π S x = false := by simp [observe, hS]
    simp only [Function.comp_apply, setUp, correction, hz, Bool.false_eq_true,
      ↓reduceIte, h.2 x hx S hS, hinc, hexc, mul_assoc]

end IsingBounds.Local
