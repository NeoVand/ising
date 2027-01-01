import OpeningCross
import Mathlib.Analysis.SpecificLimits.Normed

/-! Adaptive slab cuts. A bounded exponential load in each window
follows by averaging the cyclic height kernel, uniformly in the phase.
A vertical edge is indexed by its lower endpoint. -/
noncomputable section
open IsingCover IsingCover.Graph FieldParity Finset Real
open scoped Classical
namespace Opening

variable {V E : Type*} {n : ℕ} {q C N : ℝ} {D : Finset V} {W : Finset (Fin n)}

def cycle [NeZero n] (i j : Fin n) := min (i-j).val (n-(i-j).val)

def load [NeZero n] (q : ℝ) (z : V → Fin n) (D : Finset V) (i : Fin n) :=
  ∑ x ∈ D, q ^ cycle i (z x)

theorem geometric_window (hq : 0 ≤ q) (hl : q < 1) (f : Fin n → ℕ)
    (hf : Function.Injective f) (W : Finset (Fin n)) :
    ∑ i ∈ W, q^(f i) ≤ (1-q)⁻¹ := by
  have hu := (summable_geometric_of_lt_one hq hl).sum_le_tsum
    (W.image f) (fun i _ => pow_nonneg hq i)
  rwa [sum_image hf.injOn,tsum_geometric_of_lt_one hq hl] at hu

variable [NeZero n]

theorem cycle_sum (hq : 0 ≤ q) (hl : q < 1) (j : Fin n) (W : Finset (Fin n)) :
    ∑ i ∈ W, q^(cycle i j) ≤ 2*(1-q)⁻¹ := by
  have hf : Function.Injective (fun i : Fin n => (i-j).val) :=
    fun _ _ he => sub_left_inj.mp (Fin.ext he)
  have hg : Function.Injective (fun i : Fin n => n-(i-j).val) := by
    intro a b he
    apply hf
    dsimp only at he ⊢
    omega
  rw [two_mul]
  apply le_trans _ (add_le_add (geometric_window hq hl _ hf W) (geometric_window hq hl _ hg W))
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro i _
  unfold cycle
  rcases le_total (i-j).val (n-(i-j).val) with hi|hi
  · rw [min_eq_left hi]
    exact le_add_of_nonneg_right (pow_nonneg hq _)
  · rw [min_eq_right hi]
    exact le_add_of_nonneg_left (pow_nonneg hq _)

theorem good_window (hq : 0 ≤ q) (hl : q < 1) (z : V → Fin n)
    (hC : 0 ≤ C) (hD : (D.card:ℝ) ≤ C*n) (hW : (n:ℝ) ≤ 8*N*W.card) :
    ∃ i ∈ W, load q z D i ≤ 16*N*C*(1-q)⁻¹ := by
  have hw : W.Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty.mp h] at hW
    have hn : 0 < (n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
    simp only [card_empty,Nat.cast_zero,mul_zero] at hW
    exact hn.not_ge hW
  by_contra! hf
  have hh := sum_lt_sum_of_nonempty hw hf
  rw [sum_const,nsmul_eq_mul] at hh
  unfold load at hh
  rw [sum_comm] at hh
  have hm := hh.trans_le (sum_le_sum fun x _ => cycle_sum hq hl (z x) W)
  rw [sum_const,nsmul_eq_mul] at hm
  have he := hD.trans (mul_le_mul_of_nonneg_left hW hC)
  have hb := mul_le_mul_of_nonneg_right he (by positivity : 0 ≤ 2*(1-q)⁻¹)
  linarith

theorem ports_bound {G : Graph V E} {z : V → Fin n} {i : Fin n}
    (hq : 0 ≤ q) (F : Finset E) (hin : Set.InjOn G.src F)
    (hs : ∀ e ∈ F, G.src e ∈ D ∧ z (G.src e) = i) :
    (F.card:ℝ) ≤ load q z D i := by
  have ht : F.image G.src ⊆ D := by
    intro x hx
    obtain ⟨e,he,rfl⟩ := mem_image.mp hx
    exact (hs e he).1
  unfold load
  have hw := sum_le_sum_of_subset_of_nonneg (f := fun x => q ^ cycle i (z x)) ht
    (fun x _ _ => pow_nonneg hq _)
  rw [sum_image hin] at hw
  have he : ∑ e ∈ F, q^cycle i (z (G.src e)) = (F.card:ℝ) := by
    have : ∀ e ∈ F, q^cycle i (z (G.src e)) = 1 :=
      fun e h => by simp [cycle,(hs e h).2]
    rw [sum_congr rfl this]
    simp
  exact he ▸ hw

end Opening
#print axioms Opening.geometric_window
#print axioms Opening.cycle_sum
#print axioms Opening.good_window
#print axioms Opening.ports_bound
