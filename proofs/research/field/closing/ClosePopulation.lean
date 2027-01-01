import CloseCone
import CloseBoundary

/-! Read off the short-memory estimate from geometric confinement in
two oppositely oriented cones. The transverse center of each cone can
be different. -/
noncomputable section
namespace FieldGlue.Close
open Finset Real IsingWind.Flat FieldParity.Local WindingBand
open scoped Classical

def population (K : ℕ) := 2*(2*(K:ℝ)+1)^2

theorem population_pos (K : ℕ) : 0 < population K := by unfold population; positivity

structure Cone (A : Finset Cubic) (f : Cubic → ℕ) (K : ℕ) where
  u : ℤ
  v : ℤ
  horizontal : ∀ x ∈ A, (x 1-u,x 2-v) ∈ square (K*(f x+1))

theorem Cone.layers {A : Finset Cubic} {f : Cubic → ℕ} {K : ℕ} (H : Cone A f K)
    (hz : ∀ x ∈ A, ∀ y ∈ A, f x = f y → x 0 = y 0) :
    Layers A f (population K) := by
  refine ⟨(population_pos K).le,?_⟩
  intro n
  have hc : (A.filter (fun x => f x = n)).card ≤ (square (K*(n+1))).card := by
    apply card_le_card_of_injOn (fun x : Cubic => (x 1 - H.u,x 2 - H.v))
    · intro x hx
      obtain ⟨ha,he⟩ := mem_filter.mp hx
      exact he ▸ H.horizontal x ha
    · intro x hx y hy he
      obtain ⟨ha,hx'⟩ := mem_filter.mp hx
      obtain ⟨hb,hy'⟩ := mem_filter.mp hy
      have h0 := hz x ha y hb (hx'.trans hy'.symm)
      have h1 := congrArg Prod.fst he
      have h2 := congrArg Prod.snd he
      dsimp only at h1 h2
      funext i
      fin_cases i
      · exact h0
      · change x 1 = y 1; omega
      · change x 2 = y 2; omega
  rw [square_card] at hc
  refine (Nat.cast_le.mpr hc).trans ?_
  push_cast
  calc
    _ ≤ ((2*(K:ℝ)+1) * (n+1))^2 :=
      pow_le_pow_left₀ (by positivity) (by nlinarith [(Nat.cast_nonneg (α:=ℝ) n)]) _
    _ ≤ _ := by
      rw [mul_pow,population,mul_assoc,mul_left_comm (2:ℝ)]
      exact mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg ((n:ℝ)-1)]) (sq_nonneg _)

theorem SuffixStep.cones {κ h full short : ℝ} (hp : 0 < h) (S A B : Finset Cubic)
    (j K : ℕ) (hj : 2 ≤ j) (a b : ℤ) (hab : a+j ≤ b)
    (ha : ∀ x ∈ A, x 0 ≤ a) (hb : ∀ y ∈ B, b ≤ y 0)
    (hl : Cone A (fun x => (a-x 0).toNat) K)
    (hr : Cone B (fun y => (y 0-b).toNat) K)
    (hf : full = F κ h (S ∪ A ∪ B) - F κ h (S ∪ A))
    (hs : short = F κ h (S ∪ B) - F κ h S) :
    SuffixStep κ h (coefficient h (population K) (population K) *
      exp (-(2 * speed h * j))) full short j := by
  have hL := hl.layers (fun x hx y hy he => by
    have := ha x hx
    have := ha y hy
    omega)
  have hR := hr.layers (fun x hx y hy he => by
    have := hb x hx
    have := hb y hy
    omega)
  exact .profiled S A B (cone_profile hp a b j hj hab ha hb hL hR) hf hs

end FieldGlue.Close
#print axioms FieldGlue.Close.population_pos
#print axioms FieldGlue.Close.Cone.layers
#print axioms FieldGlue.Close.SuffixStep.cones

