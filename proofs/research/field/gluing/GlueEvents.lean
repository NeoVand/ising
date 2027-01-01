import GlueProbability
import CyclicEvents

/-! Finite cover event data for the cyclic estimate, derived from
catalogue marginals. The only missing current mass is the expected
number of free odd components outside the catalogue. -/
noncomputable section
namespace FieldGlue
open Finset FieldParity IsingCover Real IsingCyclic
open scoped Classical
variable {V E I : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable [Fintype I] {G : Graph V E} {f : Mask E} {t n : ℕ}
variable {D a ε K ρ h : ℝ} {Y : I → Batch t}
variable (reg : ∀ i, Regular (Y i) (Fintype.card V) D a ε K ρ)
variable (U : (Σ i, (reg i).R) → V → Bool)

def Catalogue (G : Graph V E) (f : Mask E) : Prop :=
  Function.Injective U ∧ ∀ i r, (reg i).W r =
    ∑ z, prob G z * (if has G f U i r z then 1 else 0)

variable {reg U}

theorem Catalogue.mean (H : Catalogue reg U G f) :
    allMass G f = (∑ i, (reg i).total) + excluded G f U := by
  rw [mean_split H.1]
  simp only [Regular.total,H.2]

omit [Fintype I] in
theorem tests_eq {p : Prop} {d d' : Decidable p} :
    @ite ℝ p d 1 0 = @ite ℝ p d' 1 0 := by rw [Subsingleton.elim d d']

def Catalogue.event (H : Catalogue reg U G f)
    (hK : ∀ i, 0 ≤ G.K i) (hp : 0 ≤ h) (hh : ∀ v, h ≤ G.h v)
    (hl : FieldColor.Local G f n) (hn : 0 < n) :
    Events reg (1 - G.coverZ f / G.Z^2) (excluded G f U)
      (factor V h n * allMass G f) where
  Ω := Config V E
  fin := inferInstance
  μ := prob G
  nonneg := nonneg G hK (fun v => hp.trans (hh v))
  has := has G f U
  seam z := (Local.odd G z f).Nonempty
  out z := (omitted G f U z).Nonempty
  zero z ho h₀ hs := by
    have h₁ := split_count G f U H.1 z
    have h₂ := card_pos.mpr hs
    have h₃ := mt card_pos.mp ho
    change regularCount G f U z = 0 at h₀
    omega
  one z _ h₁ := by
    have h₂ := split_count G f U H.1 z
    change regularCount G f U z = 1 at h₁
    exact card_pos.mp (by omega)
  value := (seam_event G f).trans (sum_congr rfl fun _ _ =>
    congrArg (fun x => _ * x) tests_eq)
  marginal := H.2
  rare := (le_of_eq (sum_congr rfl fun _ _ =>
    congrArg (fun x => _ * x) tests_eq)).trans
    (lost G f U hK (fun v => hp.trans (hh v)))
  two := pairs H.1 hK hp hh hl hn

theorem Catalogue.trim (H : Catalogue reg U G f)
    (hK : ∀ i, 0 ≤ G.K i) (hp : 0 ≤ h) (hh : ∀ v, h ≤ G.h v)
    (hl : FieldColor.Local G f n) (hn : 0 < n) {bad pair : ℝ}
    (hb : excluded G f U ≤ bad) (hp' : factor V h n * allMass G f ≤ pair) :
    Nonempty (Events reg (1 - G.coverZ f / G.Z^2) bad pair) := by
  let F := H.event hK hp hh hl hn
  exact ⟨{ F with rare := F.rare.trans hb, two := F.two.trans hp' }⟩

theorem Catalogue.mass {c : ℝ} (H : Catalogue reg U G f)
    (hD : Uniform D a c) (hK : 0 ≤ K) (he : 0 ≤ ε) {bad : ℝ}
    (hb : excluded G f U ≤ bad) (ho : ∑ i, openBatch (Y i) ≤ 1) :
    allMass G f ≤ Fintype.card V * K * (1 + Regular.localCost D a c ε ρ) + bad := by
  have hv : 0 ≤ Fintype.card V*K := by positivity
  have hc : 0 ≤ Regular.localCost D a c ε ρ := by unfold Regular.localCost costFactor; positivity
  have h₁ := (abs_le.mp (Regular.all reg hD hK he)).2.trans
    (mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hc ho) hv)
  have h₂ := mul_le_of_le_one_right hv
    ((sum_le_sum fun i _ => (Y i).sandwich.2).trans ho)
  rw [H.mean]
  exact add_le_add (by linarith only [h₁,h₂]) hb

end FieldGlue
#print axioms FieldGlue.Catalogue.mean
#print axioms FieldGlue.tests_eq
#print axioms FieldGlue.Catalogue.event
#print axioms FieldGlue.Catalogue.trim
#print axioms FieldGlue.Catalogue.mass

