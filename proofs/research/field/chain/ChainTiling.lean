import ChainGrid
/-! Compare the spin sums of a tiled torus and independent cubes. -/
open IsingCover IsingCover.Periodic IsingWind.Flat Finset Real
noncomputable section
namespace TilePressure
variable {V B : Type} [AddCommGroup V] {n : ℕ} [NeZero n]
  (k h : ℝ)

def model (d : Fin 3 → V) (k h : ℝ) : Graph V (V × Fin 3) where
  src e := e.1
  dst e := e.1 + d e.2
  K _ := k
  h _ := h

def atVertex (d : Fin 3 → V) (s : Spin V) (v : V) :=
  h * spin (s v) + ∑ j, k * spin (s v) * spin (s (v+d j))

def jump (n : ℕ) : Fin 3 → Grid n := fun j => reduce n (axis j)
def readTile (e : B × Grid n ≃ V) : Spin V ≃ (B → Spin (Grid n)) :=
  (Equiv.arrowCongr e.symm (Equiv.refl Bool)).trans (Equiv.curry _ _ _)

omit [NeZero n] in
theorem at_vertex_bound (e : B × Grid n ≃ V) (d : Fin 3 → V)
    (ht : ∀ b a j, a j ≠ -1 → e (b,a+jump n j) = e (b,a) + d j)
    (s : Spin V) (b : B) (a : Grid n) :
    |atVertex k h d s (e (b,a)) - atVertex k h (jump n) (readTile e s b) a| ≤
      ∑ j, seam k a j := by
  have he (a : Grid n) : readTile e s b a = s (e (b,a)) := rfl
  simp only [atVertex,he,add_sub_add_left_eq_sub,← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro j _
  by_cases h' : a j = -1
  · simp only [seam,h',↓reduceIte]
    apply (abs_sub _ _).trans
    have hs (x : Bool) : |spin x| = 1 := by cases x <;> simp [spin]
    simp only [abs_mul,hs,mul_one]
    exact (two_mul _).symm.le
  simp [ht b a j h',seam,h']

variable [Fintype V] [Fintype B]
def energy (d : Fin 3 → V) (s : Spin V) := ∑ v, atVertex k h d s v

theorem weight (d : Fin 3 → V) (s : Spin V) :
    (model d k h).weight s = exp (energy k h d s) := by
  rw [Graph.weight_exp,Fintype.sum_prod_type]
  simp only [energy,atVertex,model,sum_add_distrib]

theorem total_bound (e : B × Grid n ≃ V) (d : Fin 3 → V)
    (ht : ∀ b a j, a j ≠ -1 → e (b,a+jump n j) = e (b,a) + d j)
    (s : Spin V) :
    |energy k h d s - ∑ b, energy k h (jump n) (readTile e s b)| ≤
      Fintype.card V * (6*|k|/(n:ℝ)) := by
  have hv : Fintype.card V = Fintype.card B * Fintype.card (Grid n) := by
    rw [← Fintype.card_prod, Fintype.card_congr e]
  have hs : ∑ _ : B, ∑ a : Grid n, ∑ j, seam k a j =
      Fintype.card V * (6*|k|/(n:ℝ)) := by
    simp only [seams,sum_const,card_univ,nsmul_eq_mul,hv,Nat.cast_mul,mul_assoc]
  rw [← hs,energy,← Equiv.sum_comp e,Fintype.sum_prod_type,← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro b _
  rw [energy,← sum_sub_distrib]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun a _ => at_vertex_bound k h e d ht s b a)

end TilePressure
#print axioms TilePressure.at_vertex_bound
#print axioms TilePressure.weight
#print axioms TilePressure.total_bound
