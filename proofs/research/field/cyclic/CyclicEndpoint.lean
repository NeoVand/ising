import CyclicEvents
import PoleBridge

/-! Endpoint comparison. All inputs are local or concern discarded
configurations, one-block sums, or deterministic error budgets. -/
noncomputable section
namespace IsingCyclic
open Finset IsingBand WindingBand Real
open scoped Classical

variable {p : Pole.Law} {t V : ℕ} {x : Offset} {m d e : ℝ}

def SubLaw (p : Pole.Law) :=
  ∀ t : ℕ, ∑ j ∈ range (t+1), ∑ u ∈ (p j).coeff.support, (p j).coeff u ≤ 1

theorem SubLaw.tilt (h : SubLaw p) : Pole.Tilt p 0 := by
  intro f _ n
  simpa [Pole.weight] using h n

theorem SubLaw.open_mass {I J A : Type} [Fintype I] [Fintype J] {G : I → Batch t}
    {U : J → Batch t} {B : Book A p} (h : SubLaw p) (hp : Pole.Positive p)
    (atlas : Atlas (Sum.elim G U) B x) :
    ∑ i, openBatch (G i) ≤ 1 := by
  have hr := h.tilt.reach_bound hp t t (d := fun u => (u.1:ℝ)) (.inl rfl) x
  rw [Pole.reach,sum_range_succ',← atlas.rooted,Fintype.sum_sum_type] at hr
  simp only [Pole.weight,zero_mul,exp_zero,mul_one] at hr
  change (∑ i, openBatch (G i)) + (∑ j, openBatch (U j)) + _ ≤ _ at hr
  have hh : 0 ≤ ∑ j, openBatch (U j) :=
    sum_nonneg fun j _ => (U j).sandwich.1.trans (U j).sandwich.2
  exact le_trans ((le_add_of_nonneg_right hh).trans
    (le_add_of_nonneg_right (hp.positive_block 0 t x))) hr

def chosen (D a : ℝ) := if ha : 0 < a then (uniform D ha).choose else 0

theorem chosen_uniform (D : ℝ) {a : ℝ} (ha : 0 < a) : Uniform D a (chosen D a) := by
  rw [chosen,dite_eq_left ha]
  exact (uniform D ha).choose_spec

/-- A finite-volume packet. The two regularity errors, physical seam
parameters, and discarded mass can depend on the endpoint. -/
structure Packet (p : Pole.Law) (m : ℝ) (t V : ℕ) (x : Offset) (d e : ℝ) where
  I : Type
  J : Type
  A : Type
  fi : Fintype I
  fj : Fintype J
  G : I → Batch t
  U : J → Batch t
  B : Book A p
  full : Atlas (Sum.elim G U) B x
  D : ℝ
  a : ℝ
  ε : ℝ
  ρ : ℝ
  bad : ℝ
  pair : ℝ
  small : ℝ
  he : 0 ≤ ε
  ha : 0 < a
  reg : ∀ i, Regular (G i) V D a ε (2*rate m t) ρ
  events : Events reg d bad pair
  omitted : (∑ j, openBatch (U j)) ≤ small
  budget : bad + pair + V * (2*rate m t) * (Regular.localCost D a (chosen D a) ε ρ + small) ≤ e

attribute [instance] Packet.fi Packet.fj

theorem Packet.compare (h : Packet p m t V x d e) (hp : Pole.Positive p) (hs : SubLaw p) :
    |d - V * (2*rate m t) * (Pole.unrooted p t).coeff x| ≤ e := by
  have hk : 0 ≤ 2*rate m t := mul_nonneg (by norm_num) (rate_pos _ _).le
  exact (comparison h.full h.reg (chosen_uniform h.D h.ha) hk h.he h.events.bound
    (hs.open_mass hp h.full) h.omitted).trans h.budget

end IsingCyclic
#print axioms IsingCyclic.SubLaw.tilt
#print axioms IsingCyclic.SubLaw.open_mass
#print axioms IsingCyclic.chosen_uniform
#print axioms IsingCyclic.Packet.compare

