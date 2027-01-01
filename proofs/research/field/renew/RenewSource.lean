import RenewFew
import RenewReflection

/-! Supply all open-law inputs from physical letters and elementary
single-sample and finite-family estimates on two-source configurations. -/
noncomputable section
open Finset Real IsingBand WindingBand IsingCyclic Filter Topology
open scoped Classical
namespace FieldParity.Local.Renew
variable {p : Pole.Law} {a c m κ h : ℝ}
open TilePressure IsingWind.Flat
variable {A : Type} {B : ℕ} {D ν σ K L : ℝ} {E : Alphabet A B}
variable {X : Type} [NormedAddCommGroup X] {proj : Cubic → X} {ap : ℝ}

theorem from_sources (hk : 0 < κ) (hh : 0 < h)
    (hm : m = lengthRate hk hh.le (axis 0)) (P : E.Physical κ h m) (r : E.Reflection)
    (hd : 0 ≤ D) (ha : 0 < a) (loss : E.Loss D a)
    (hν : 0 < ν) (hσ : 0 < σ) (hK : 0 ≤ K)
    (count : ∀ w, w ≠ [] → tips proj ap (P.encode w) ≤ w.length + 1)
    (rare : FewTips proj ap κ h m ν σ K)
    (hc : 0 < c) (hl : 1 ≤ L) (cuts : ∀ n, 0 < n → Nonempty (Cuts P n c L)) :
    Pole.Positive E.law ∧ Pole.Cone E.law B ∧ Pole.Centered E.law ∧
    HasSum (Pole.massAt E.law) 1 ∧
    (∃ b : ℝ, 0 < b ∧ Pole.Moment E.law b) ∧
    (∃ θ : ℝ, 0 < θ ∧ Pole.Tilt E.law θ) ∧
    (∀ t, 0 < t → ∀ u, Nonempty (Witnesses E.law κ h m t u)) ∧
    (∀ z, 0 < Pole.massAt E.law (E.height z,E.shift z)) := by
  obtain ⟨hs,b,hb,hb'⟩ := P.probability hk hh.le hm hd ha loss hν hσ hK
    (few_of_tips count rare) hc (ends_of_cuts hk.le hh hl cuts)
  exact ⟨E.positive,E.supported,r.centered,hs,⟨b,hb,hb'⟩,
    Pole.tilt_exists E.positive hs E.supported r.centered hb hb',
    fun _ ht u => ⟨P.witness ht u⟩,E.atom⟩

end FieldParity.Local.Renew
#print axioms FieldParity.Local.Renew.from_sources
