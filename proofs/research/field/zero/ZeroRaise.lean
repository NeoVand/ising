import ZeroShift
noncomputable section
namespace FieldParity.Local.Zero
open Finset IsingCover Real Filter Topology IsingWind.Flat
open scoped Classical
variable {V E : Type} [DecidableEq V]

variable [Fintype V] [Fintype E] (G : Graph V E)

theorem raise_mono (hk : ∀ e, 0 ≤ G.K e) (hh : ∀ v, 0 ≤ G.h v)
    (d : V → ℝ) (hd : ∀ v, 0 ≤ d v) (U A : Finset V) :
    avg G A ≤ avg (raised G d U) A := by
  induction U using Finset.induction_on with
  | empty => rw [raised_empty]
  | @insert x U hx ih =>
    apply ih.trans
    let F := raised G d U
    have hp : ∀ v, 0 ≤ F.h v := fun v =>
      add_nonneg (hh v) (ite_nonneg (hd v) le_rfl)
    have he : spinJoint F A {x} = spinSum F (flip x A) := by
      unfold spinJoint spinSum
      apply sum_congr rfl
      intro s _
      rw [flip_eval,show monomial {x} s = spin (s x) by simp [monomial]]
      ring
    have ht := gks₂ F hk hp A {x}
    rw [cov,he,avg,avg,div_mul_div_comm,sub_nonneg,div_le_div_iff₀
      (mul_pos F.Z_pos F.Z_pos) F.Z_pos,←mul_assoc] at ht
    have hb := (mul_le_mul_iff_left₀ F.Z_pos).mp ht
    have hz : (raised G d (insert x U)).Z =
        cosh (d x)*F.Z + sinh (d x)*spinSum F {x} := by
      simpa [F,flip,show ∀ H : Graph V E, spinSum H ∅ = H.Z by
        intro H; simp [spinSum,monomial,Graph.Z]] using raised_insert G d hx ∅
    rw [avg,avg,div_le_div_iff₀ F.Z_pos (raised G d (insert x U)).Z_pos,hz,
      raised_insert G d hx]
    change spinSum F A * _ ≤ (cosh (d x)*spinSum F A +
      sinh (d x)*spinSum F (flip x A))*F.Z
    linarith only [mul_le_mul_of_nonneg_left hb (sinh_nonneg_iff.mpr (hd x))]

def profile (h : V → ℝ) : Graph V E := {G with h := h}

omit [Fintype E] in
theorem profile_eq (h : V → ℝ) : raised G (fun v => h v - G.h v) univ = profile G h := by
  simp [profile,raised]

theorem profile_mono (hk : ∀ e, 0 ≤ G.K e) (hh : ∀ v, 0 ≤ G.h v)
    (h : V → ℝ) (hu : ∀ v, G.h v ≤ h v) (A : Finset V) :
    avg G A ≤ avg (profile G h) A := by
  rw [←profile_eq]
  exact raise_mono G hk hh _ (fun v => sub_nonneg.mpr (hu v)) _ _

end FieldParity.Local.Zero
#print axioms FieldParity.Local.Zero.raise_mono
#print axioms FieldParity.Local.Zero.profile_mono
