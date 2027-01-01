import ZeroVolume
import ZeroSimon
noncomputable section
namespace FieldParity.Local.Zero
open Finset IsingCover Real Filter Topology IsingWind.Flat
open scoped Classical
variable {V E : Type} [DecidableEq V]

variable [Fintype V] [Fintype E] (G : Graph V E)
abbrev Net (V : Type) := ℕ → V → Finset V
def outside (B : Net V) (r : ℕ) (x : V) := univ \ B r x
def row (J : Finset V) (x : V) := ∑ y ∈ J, avg G (pair x y)
def bound (r : ℕ) : ℕ := (2*r+1)^3

structure Growth (B : Net V) : Prop where
  nested : ∀ x i j, i ≤ j → B i x ⊆ B j x
  add : ∀ {x y z r s}, y ∈ B r x → z ∈ B s y → z ∈ B (r+s) x
  chart : ∀ r, Cover G (B r) (B (r+1)) (bound (r+1))

def contraction (B : Net V) (R : ℕ) :=
  ∀ x, ∃ w : V → ℝ, (∀ y, 0 ≤ w y) ∧
    (∑ y ∈ B R x, w y) ≤ exp (-1) ∧
    ∀ z ∉ B R x, avg G (pair x z) ≤ ∑ y ∈ B R x, w y * avg G (pair y z)

variable {B : Net V} {R : ℕ}

theorem row_le
    (ht : contraction G B R) {J : Finset V} (x : V)
    (hj : ∀ z ∈ J, z ∉ B R x) {M : ℝ} (hm : 0 ≤ M)
    (ha : ∀ y ∈ B R x, row G J y ≤ M) :
    row G J x ≤ exp (-1) * M := by
  obtain ⟨w,hw,hs,hz⟩ := ht x
  apply (sum_le_sum (s:=J) fun z h => hz z (hj z h)).trans
  rw [sum_comm]
  apply le_trans _ (mul_le_mul_of_nonneg_right hs hm)
  rw [sum_mul]
  apply sum_le_sum
  intro y hy
  rw [←mul_sum]
  exact mul_le_mul_of_nonneg_left (ha y hy) (hw y)

def budget (R : ℕ) : ℝ := (bound (R+1) : ℝ) / (1-exp (-1))

theorem budget_pos (R : ℕ) : 0 ≤ budget R :=
  div_nonneg (by positivity) (sub_nonneg.mpr (exp_le_one_iff.mpr (by norm_num)))

theorem global_row (hk : ∀ i, 0 ≤ G.K i) (hh : ∀ v, 0 ≤ G.h v)
    (hg : Growth G B) (ht : contraction G B R) (x : V) : row G univ x ≤ budget R := by
  obtain ⟨u,_,hu⟩ := exists_max_image univ (row G univ) ⟨x,mem_univ _⟩
  apply (hu x (mem_univ _)).trans
  have hrow : 0 ≤ row G univ u := sum_nonneg fun _ _ => gks₁ G hk hh _
  have hc : row G (B R u) u ≤ (bound (R+1) : ℝ) := by
    apply le_trans _ (Nat.cast_le.mpr ((hg.chart R).cap u))
    simpa [row] using (sum_le_sum (s:=B R u) (fun y _ =>
      (show avg G (pair u y) ≤ 1 from (div_le_one G.Z_pos).mpr
        ((le_abs_self _).trans (sum_bound G _)))))
  have ho := row_le G ht (J:=univ \ B R u) u (fun z hz => (mem_sdiff.mp hz).2) hrow
    (fun y _ => le_trans (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun z _ _ =>
      gks₁ G hk hh (pair y z))) (hu y (mem_univ _)))
  have he : row G (univ \ B R u) u + row G (B R u) u = row G univ u :=
    sum_sdiff (subset_univ _)
  rw [budget,le_div_iff₀ (sub_pos.mpr (exp_lt_one_iff.mpr (by norm_num)))]
  linarith

end FieldParity.Local.Zero
#print axioms FieldParity.Local.Zero.row_le
#print axioms FieldParity.Local.Zero.budget_pos
#print axioms FieldParity.Local.Zero.global_row
