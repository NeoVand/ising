import Cover
import Tower

/-! Three genuine periodic refinements, their volumes and pressure, and the
selection of the shortest period. The winding exponents are inputs. -/
open IsingCover IsingCover.Periodic IsingTower Filter Topology
noncomputable section
namespace IsingGeometry
variable {A I : Type} [AddCommGroup A]

structure Cell (A : Type) [AddCommGroup A] where
  Γ : AddSubgroup A
  a : Character Γ
  b : Character a.kernel
  c : Character b.kernel
  f : Fintype (A ⧸ Γ)

namespace Cell
variable (s : Cell A)
def vol : ℝ := @Fintype.card _ s.f
abbrev f1 : Fintype (A ⧸ s.a.kernel) := by
  letI := s.f
  exact Fintype.ofEquiv _ s.a.encoding.symm
abbrev f2 : Fintype (A ⧸ s.b.kernel) := by
  letI := s.f1
  exact Fintype.ofEquiv _ s.b.encoding.symm
abbrev f3 : Fintype (A ⧸ s.c.kernel) := by
  letI := s.f2
  exact Fintype.ofEquiv _ s.c.encoding.symm

open scoped Classical
variable [Fintype I] (d : I → A) (J : I → ℝ) (h : ℝ)
def p := letI := s.f; (lattice s.Γ d J h).pressure
def p3 := letI := s.f3; (lattice s.c.kernel d J h).pressure
def q0 := letI := s.f; (lattice s.Γ d J h).prob (s.a.Winding d)
def q1 := letI := s.f1; (lattice s.a.kernel d J h).prob (s.b.Winding d)
def q2 := letI := s.f2; (lattice s.b.kernel d J h).prob (s.c.Winding d)

theorem step : s.p d J h - s.p3 d J h =
    loss (s.q0 d J h)/(2*s.vol) + loss (s.q1 d J h)/(4*s.vol) +
    loss (s.q2 d J h)/(8*s.vol) := by
  let := s.f
  let := s.f1
  let := s.f2
  let := s.f3
  have x := s.a.tower d J h
  have y := s.b.tower d J h
  have z := s.c.tower d J h
  rw [s.a.volume, Nat.cast_mul, Nat.cast_ofNat, show ∀ t : ℝ, 2*(t*2)=4*t by intro t; ring] at y
  rw [s.b.volume,s.a.volume, Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat,
    show ∀ t : ℝ, 2*(t*2*2)=8*t by intro t; ring] at z
  unfold p p3 q0 q1 q2 loss vol
  rw [← x, ← y, ← z]
  ring

theorem same_terminal (t : Cell A) (he : s.c.kernel = t.Γ) :
    s.p3 d J h = t.p d J h := by
  suffices ∀ (U V : AddSubgroup A), U = V → ∀ (i : Fintype (A ⧸ U)) (j : Fintype (A ⧸ V)),
      (letI := i; (lattice U d J h).pressure) =
      (letI := j; (lattice V d J h).pressure) from this _ _ he _ _
  rintro U _ rfl i j
  rw [Subsingleton.elim i j]

theorem fixed_shape (S : ℕ → Cell A) {P x y z V : ℝ}
    (hV : 0 < V) (hp : Tendsto (fun n => (S n).p d J h) atTop (𝓝 P))
    (hv : ∀ᶠ n in atTop, (S n).vol = V*(n:ℝ)^3)
    (he : ∀ᶠ n in atTop, (S n).c.kernel = (S (2*n)).Γ)
    (ha : 0 < x) (hb : 0 < y) (hc : 0 < z)
    (hx : Rate (fun n => (S n).q0 d J h) x)
    (hy : Rate (fun n => (S n).q1 d J h) y)
    (hz : Rate (fun n => (S n).q2 d J h) z) :
    Tendsto (fun n : ℕ => -Real.log ((S n).p d J h - P)/n) atTop
      (𝓝 (min (min x y) z)) := by
  refine IsingTower.tower hp hV ha hb hc hx hy hz ?_
  filter_upwards [hv,he] with n v e
  rw [← (S n).same_terminal d J h _ e, step, v, ← mul_assoc, ← mul_assoc, ← mul_assoc]

end Cell



/-- The cost of a cheapest odd period in a single character. -/
def Cheapest {Γ : AddSubgroup A} (χ : Character Γ) (ξ : A → ℝ) (x : ℝ) : Prop :=
  (∃ v ∈ Γ, χ.bit v = true ∧ ξ v = x) ∧ (∀ v ∈ Γ, χ.bit v = true → x ≤ ξ v)

def Shortest (Γ : AddSubgroup A) (ξ : A → ℝ) (x : ℝ) : Prop :=
  (∃ v ∈ Γ, v ≠ 0 ∧ ξ v = x) ∧ (∀ v ∈ Γ, v ≠ 0 → x ≤ ξ v)

lemma Cheapest.ge {Γ : AddSubgroup A} {χ : Character Γ} {ξ : A → ℝ} {x : ℝ}
    (h : Cheapest χ ξ x) {m : ℝ} (l : ∀ v ∈ Γ, v ≠ 0 → m ≤ ξ v) : m ≤ x := by
  obtain ⟨v,hv,b,rfl⟩ := h.1
  exact l v hv (by rintro rfl; rw [χ.zero] at b; contradiction)

/-- A shortest period cannot survive all three halvings. -/
theorem select (s : Cell A) {m x y z : ℝ} {ξ : A → ℝ}
    (double : ∀ v ∈ s.c.kernel, ∃ u ∈ s.Γ, v = u + u)
    (dil : ∀ u, ξ (u+u) = 2 * ξ u)
    (pos : 0 < m) (l : Shortest s.Γ ξ m)
    (a : Cheapest s.a ξ x) (b : Cheapest s.b ξ y) (c : Cheapest s.c ξ z) :
    min (min x y) z = m := by
  apply le_antisymm
  · obtain ⟨v,hv,nv,vm⟩ := l.1
    cases ea : s.a.bit v with
    | true => exact le_trans (min_le_of_left_le (min_le_left _ _)) ((a.2 v hv ea).trans_eq vm)
    | false =>
      have h₁ : v ∈ s.a.kernel := ⟨hv,ea⟩
      cases eb : s.b.bit v with
      | true => exact le_trans (min_le_of_left_le (min_le_right _ _)) ((b.2 v h₁ eb).trans_eq vm)
      | false =>
        have h₂ : v ∈ s.b.kernel := ⟨h₁,eb⟩
        cases ec : s.c.bit v with
        | true => exact le_trans (min_le_right _ _) ((c.2 v h₂ ec).trans_eq vm)
        | false =>
          obtain ⟨u,hu,rfl⟩ := double v ⟨h₂,ec⟩
          have nu : u ≠ 0 := by rintro rfl; simp at nv
          linarith [l.2 u hu nu, dil u]
  · exact le_min (le_min (a.ge l.2) (b.ge (fun v hv => l.2 v hv.1)))
      (c.ge (fun v hv => l.2 v hv.1.1))

end IsingGeometry
#print axioms IsingGeometry.Cell.step
#print axioms IsingGeometry.Cell.same_terminal
#print axioms IsingGeometry.Cell.fixed_shape
#print axioms IsingGeometry.Cheapest.ge
#print axioms IsingGeometry.select

