import SlabTorusMatrix

/-! Physical two-spin insertions as a signed sum of squared matrix entries. -/
noncomputable section
namespace FieldParity.Local.Zero.Biased
open Finset IsingBand Real WindingBand TransferBridge IsingCover FieldGlue.Box
open IsingWind.Flat TilePressure
open scoped Classical Fin.CommRing
variable {n t : ℕ} [NeZero n] [NeZero t] {κ : ℝ}

theorem plain_energy (hn : 3 ≤ n) (κ h : ℝ) (s : Layers t n) :
    (lattice t (0:Mom n) κ h).weight (encode t n s) =
      ∏ j, Mat n κ h (s j) (s (j+1)) := by
  rw [FieldGlue.Box.energy]
  have he (j : Fin t) : jump (0:Mom n) j = 0 := by simp [WindingBand.jump]
  have hstep (j : Fin t) := seam_step hn κ h (0:Mom n) s j
  simp only [he,WindingBand.move_zero] at hstep
  simp only [hstep,←exp_sum,sum_add_distrib,spinEnergy,he]
  congr 2
  exact (Equiv.sum_comp (Equiv.addRight (1:Fin t)) (inPlane s κ h)).symm

theorem signed_cycle (hn : 3 ≤ n) (κ h : ℝ) (A : Finset (Pt (t+t) n n))
    (f : Finset (Mom n) → Finset (Mom n) → ℝ)
    (he : ∀ s : Layers (t+t) n, monomial A (encode (t+t) n s) =
      f (s ((0:Fin t).castAdd t)) (s (Fin.natAdd t (0:Fin t)))) :
    spinSum (lattice (t+t) (0:Mom n) κ h) A =
      ∑ x, ∑ y, f x y * ((transfer n κ h ^ t) x y)^2 := by
  simp_rw [←transfer_pair]
  rw [←half_cycle,spinSum]
  symm
  apply Fintype.sum_equiv (encode (t+t) n)
  intro s
  rw [he,plain_energy hn,mul_comm]

theorem signed_pair (hn : 3 ≤ n) (κ h : ℝ) (t : ℕ) [NeZero t] :
    spinSum (lattice (t+t) (0:Mom n) κ h) (pair 0 (antipode_site n t)) =
      ∑ x, ∑ y, sectionSpin x * sectionSpin y * ((transfer n κ h ^ t) x y)^2 := by
  apply signed_cycle hn κ h _ (fun x y => sectionSpin x * sectionSpin y)
  intro s
  rw [Suscept.pair_eval,FieldGlue.Box.atom,FieldGlue.Box.atom]
  rfl

theorem signed_first (hn : 3 ≤ n) (κ h : ℝ) (t : ℕ) [NeZero t] :
    spinSum (lattice (t+t) (0:Mom n) κ h) {0} =
      ∑ x, ∑ y, sectionSpin x * ((transfer n κ h ^ t) x y)^2 := by
  apply signed_cycle hn κ h _ (fun x _ => sectionSpin x)
  intro s
  rw [monomial,prod_singleton,FieldGlue.Box.atom]
  rfl

theorem signed_last (hn : 3 ≤ n) (κ h : ℝ) (t : ℕ) [NeZero t] :
    spinSum (lattice (t+t) (0:Mom n) κ h) {antipode_site n t} =
      ∑ x, ∑ y, sectionSpin y * ((transfer n κ h ^ t) x y)^2 := by
  apply signed_cycle hn κ h _ (fun _ y => sectionSpin y)
  intro s
  rw [monomial,prod_singleton,FieldGlue.Box.atom]
  rfl

theorem signed_cov {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
    (G : Graph V E) (x y : V) :
    G.covariance y x = avg G (pair x y) - avg G {x} * avg G {y} := by
  simp only [avg,spinSum,Suscept.pair_eval,Graph.covariance,Graph.mean,Graph.moment]
  simp [monomial,mul_comm,mul_assoc]

end FieldParity.Local.Zero.Biased
#print axioms FieldParity.Local.Zero.Biased.signed_pair
#print axioms FieldParity.Local.Zero.Biased.signed_first
#print axioms FieldParity.Local.Zero.Biased.signed_last
#print axioms FieldParity.Local.Zero.Biased.signed_cov
