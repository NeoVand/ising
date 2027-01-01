import SlabConverseMatrix
import SlabConverseJoin

/-! Physical two-spin insertions as a signed sum of squared matrix entries. -/
noncomputable section
namespace FieldParity.Local.Zero
open Finset IsingBand Real WindingBand TransferBridge IsingCover FieldGlue.Box
open IsingWind.Flat TilePressure
open scoped Classical Fin.CommRing
variable {n t : ℕ} [NeZero n] [NeZero t] {κ : ℝ}

theorem plain_energy (hn : 3 ≤ n) (κ : ℝ) (s : Layers t n) :
    (lattice t (0:Mom n) κ 0).weight (encode t n s) =
      ∏ j, Mat n κ 0 (s j) (s (j+1)) := by
  rw [FieldGlue.Box.energy]
  have he (j : Fin t) : jump (0:Mom n) j = 0 := by simp [WindingBand.jump]
  have hstep (j : Fin t) := seam_step hn κ 0 (0:Mom n) s j
  simp only [he,WindingBand.move_zero] at hstep
  simp only [hstep,←exp_sum,sum_add_distrib,spinEnergy,he]
  congr 2
  exact (Equiv.sum_comp (Equiv.addRight (1:Fin t)) (inPlane s κ 0)).symm

def antipode_site (n t : ℕ) [NeZero n] [NeZero t] : Pt (t+t) n n :=
  (Fin.natAdd t (0:Fin t),0)

def sectionSpin (x : Finset (Mom n)) := Spin.spin x 0

theorem signed_cycle (hn : 3 ≤ n) (κ : ℝ) (A : Finset (Pt (t+t) n n))
    (f : Finset (Mom n) → Finset (Mom n) → ℝ)
    (he : ∀ s : Layers (t+t) n, monomial A (encode (t+t) n s) =
      f (s ((0:Fin t).castAdd t)) (s (Fin.natAdd t (0:Fin t)))) :
    spinSum (lattice (t+t) (0:Mom n) κ 0) A =
      ∑ x, ∑ y, f x y * ((transfer n κ ^ t) x y)^2 := by
  simp_rw [←transfer_pair]
  rw [←half_cycle,spinSum]
  symm
  apply Fintype.sum_equiv (encode (t+t) n)
  intro s
  rw [he,plain_energy hn,mul_comm]

theorem signed_pair (hn : 3 ≤ n) (κ : ℝ) (t : ℕ) [NeZero t] :
    spinSum (lattice (t+t) (0:Mom n) κ 0) (pair 0 (antipode_site n t)) =
      ∑ x, ∑ y, sectionSpin x * sectionSpin y * ((transfer n κ ^ t) x y)^2 := by
  apply signed_cycle hn κ _ (fun x y => sectionSpin x * sectionSpin y)
  intro s
  rw [Suscept.pair_eval,FieldGlue.Box.atom,FieldGlue.Box.atom]
  rfl

theorem signed_zero (hn : 3 ≤ n) (hk : 0 ≤ κ) (t : ℕ) [NeZero t] :
    (∑ x, ∑ y, sectionSpin x * ((transfer n κ ^ t) x y)^2) = 0 := by
  let G := lattice (t+t) (0:Mom n) κ 0
  have hs : avg G {0} = 0 := le_antisymm
    (by simpa using wick G (fun _ => hk) (fun _ => rfl) (mem_singleton_self 0))
    (gks₁ G (fun _ => hk) (fun _ => le_rfl) _)
  have he : spinSum G {0} = 0 :=
    (div_eq_zero_iff.mp hs).resolve_right G.Z_pos.ne'
  exact (signed_cycle hn κ {0} (fun x _ => sectionSpin x) (t:=t) (fun s => by
    rw [monomial,prod_singleton,FieldGlue.Box.atom]; rfl)).symm.trans he

end FieldParity.Local.Zero
#print axioms FieldParity.Local.Zero.signed_pair
#print axioms FieldParity.Local.Zero.signed_zero

