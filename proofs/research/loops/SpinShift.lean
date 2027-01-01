import SpinBasis
open Finset IsingBand
noncomputable section
namespace Spin

/-! # Exact translation covariance from spin weights

Translations permute the spin configurations and preserve the physical
matrix. Uniqueness of the Perron transition suffices; the eigenvector
itself need not have a specified normalization. -/

variable {n : ℕ} [NeZero n] {κ h : ℝ}

def move (t : Mom n) : Equiv.Perm (Finset (Mom n)) :=
  Equiv.finsetCongr (Equiv.addLeft t)

theorem move_subset (t : Mom n) (X Y : Finset (Mom n)) :
    move t X ⊆ move t Y ↔ X ⊆ Y := by
  simp [move]

theorem spin_move (t : Mom n) (X : Finset (Mom n)) (i : Mom n) :
    spin (move t X) (t+i) = spin X i := by
  simp [spin, down, move, mem_map_equiv]

theorem step_move (t : Mom n) (X Y : Finset (Mom n)) :
    step (square n) κ h (move t X) (move t Y) = step (square n) κ h X Y := by
  have ht (i j : Mom n) :
      j ∈ (square n).adj i ↔ t+j ∈ (square n).adj (t+i) := by
    simp [square, add_assoc, add_sub_assoc]
  have ha : (∑ i, ∑ j ∈ (square n).adj i, spin Y i * spin Y j) =
      ∑ i, ∑ j ∈ (square n).adj i, spin (move t Y) i * spin (move t Y) j := by
    refine sum_equiv (Equiv.addLeft t) (by simp) fun i _ => ?_
    refine sum_equiv (Equiv.addLeft t) (fun j => ht i j) fun j _ => ?_
    change _ = spin (move t Y) (t+i) * spin (move t Y) (t+j)
    rw [spin_move, spin_move]
  have hb : (∑ i, spin X i * spin Y i) = ∑ i, spin (move t X) i * spin (move t Y) i := by
    refine sum_equiv (Equiv.addLeft t) (by simp) fun i _ => ?_
    change _ = spin (move t X) (t+i) * spin (move t Y) (t+i)
    rw [spin_move, spin_move]
  have hc : (∑ i, spin Y i) = ∑ i, spin (move t Y) i := by
    exact sum_equiv (Equiv.addLeft t) (by simp) fun i _ => (spin_move t Y i).symm
  rw [step, step, ← ha, ← hb, ← hc]

theorem kernel_move {w : Fn (Mom n)} {lam : ℝ}
    (hw : ∀ x, 0 < w x) (he : ∀ x, evolve (step (square n) κ h) w x = lam*w x)
    (t : Mom n) (X Y : Finset (Mom n)) :
    kernel (step (square n) κ h) w (move t X) (move t Y) =
    kernel (step (square n) κ h) w X Y := by
  let v := w ∘ move t
  have hv (Z) : evolve (step (square n) κ h) v Z =
      evolve (step (square n) κ h) w (move t Z) := by
    refine sum_equiv (move t) (by simp) fun i _ => ?_
    rw [step_move]
    rfl
  have ha : 0 < lam := by
    have hl : 0 < lam * w ∅ := by
      rw [← he]
      exact sum_pos (fun i _ => mul_pos (Real.exp_pos _) (hw i)) univ_nonempty
    exact pos_of_mul_pos_left hl (hw _).le
  have eq := (perron_unique (W := step (square n) κ h) ∅ (fun _ _ => Real.exp_pos _)
    hw (fun Z => hw (move t Z)) ha he (b := lam)
    (fun Z => (hv Z).trans (he _))).2
  conv_rhs => rw [eq]
  change _ = kernel (step (square n) κ h) v X Y
  rw [kernel, kernel, step_move, hv]
  rfl

theorem coef_move (t : Mom n) (f g : Fn (Mom n)) (he : ∀ X, g (move t X) = f X) (A) :
    coef g (move t A) = coef f A := by
  symm
  suffices hh : coef f = fun Y => coef g (move t Y) from congrFun hh A
  apply unique
  intro X
  rw [← he, ← expand g (move t X)]
  refine sum_equiv (move t) ?_ (fun _ _ => rfl)
  intro Y
  rw [mem_powerset, mem_powerset, move_subset]

theorem pack_read_move {w : Fn (Mom n)} {lam : ℝ}
    (hw : ∀ x, 0 < w x) (he : ∀ x, evolve (step (square n) κ h) w x = lam*w x)
    (t : Mom n) (i k : Idx (Mom n)) :
    pack (read (step (square n) κ h) w (shift t i)) (shift t k) =
      pack (read (step (square n) κ h) w i) k := by
  let F := read (step (square n) κ h) w
  have hF (X) : F (shift t i) (move t X) = F i X := by
    symm
    refine sum_equiv (move t) (by simp) fun Y _ => ?_
    rw [kernel_move hw he]
    change hit i.1 Y * _ = hit (move t i.1) (move t Y) * _
    simp only [hit, move_subset]
  have hc := coef_move t _ _ hF k.1
  change coef (F (shift t i)) (shift t k).1 = _ at hc
  change pack (F (shift t i)) (shift t k) = pack (F i) k
  rw [pack_apply, pack_apply, hc, cost, cost, shift_card]

theorem transition_commutes {w : Fn (Mom n)} {lam : ℝ}
    (hw : ∀ x, 0 < w x) (he : ∀ x, evolve (step (square n) κ h) w x = lam*w x)
    (t : Mom n) (x : Space (Mom n)) :
    shifted t (IsingTransition n κ h w x) = IsingTransition n κ h w (shifted t x) := by
  apply PiLp.ext
  intro k
  let pr := PiLp.projₗ 1 (𝕜 := ℂ) (fun _ : Idx (Mom n) => ℂ)
  let F := read (step (square n) κ h) w
  change pr (shift t k) (op F x) = pr k (op F (shifted t x))
  rw [op_apply, op_apply, map_sum, map_sum]
  symm
  refine sum_equiv (shift t) (by simp) fun i _ => ?_
  change x (shift t i) • ((cost i.1)⁻¹ • (pack (F i)) k) =
    x (shift t i) • ((cost (shift t i).1)⁻¹ • (pack (F (shift t i))) (shift t k))
  unfold F
  rw [pack_read_move hw he, cost, cost, shift_card]

/-- Translation covariance is now a consequence. The finite input left
here is the positive Hilbert realization of the centered transition. -/
theorem ising_band {κ h p : ℝ} (hn : 3 ≤ n)
    (hr : Regime p (bond κ) (activity κ h)) {w : Fn (Mom n)} {lam : ℝ}
    (hw : ∀ x, 0 < w x) (he : ∀ x, evolve (step (square n) κ h) w x = lam*w x)
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    (L : Space (Mom n) ≃ₗ[ℂ] E) {B : E →ₗ[ℂ] E} (hB : B.IsPositive)
    (hL : ∀ x, L (IsingTransition n κ h w x) = B (L x)) :
    ∃ (S : Spectrum n) (V : Decomposition S (IsingTransition n κ h w)), Complete V ∧
      Separated S (lead p (bond κ) (activity κ h)) (err p (bond κ) (activity κ h)) :=
  simultaneous_band hn hr hw he L hB hL (transition_commutes hw he)

end Spin

#print axioms Spin.move_subset
#print axioms Spin.spin_move
#print axioms Spin.step_move
#print axioms Spin.kernel_move
#print axioms Spin.coef_move
#print axioms Spin.pack_read_move
#print axioms Spin.transition_commutes
#print axioms Spin.ising_band
