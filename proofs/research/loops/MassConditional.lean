import SpinParam
import Mathlib.Combinatorics.SetFamily.FourFunctions
open Finset
open scoped FinsetFamily
noncomputable section
namespace Spin

/-! # A path lower bound for the finite ferromagnetic covariance

The gas weight has the all-plus boundary activity. All intermediate
finite graphs may be arbitrary induced subgraphs of the cubic lattice. -/

variable {T : Type} [DecidableEq T] {p u z : ℝ}

def gas (G : Net T) (u z : ℝ) (A : Finset T) :=
  z^A.card * (1+u)^edges G A

def odds (G : Net T) (u z : ℝ) (i : T) (A : Finset T) :=
  z*(1+u)^#(G.adj i ∩ A)

def heat (G : Net T) (u z : ℝ) (i : T) (A : Finset T) :=
  odds G u z i A / (1+odds G u z i A)

def raw (s : Finset T) (W f : Fn T) := ∑ A ∈ s.powerset, W A * f A
def mean (s : Finset T) (W f : Fn T) := raw s W f / ∑ A ∈ s.powerset, W A
def cov (s : Finset T) (W f g : Fn T) := mean s W (f*g) - mean s W f * mean s W g

theorem gas_pos (G : Net T) (hu : 0 ≤ u) (hz : 0 < z) (A : Finset T) :
    0 < gas G u z A := by unfold gas; positivity

theorem odds_pos (G : Net T) (hu : 0 ≤ u) (hz : 0 < z) (i : T) (A : Finset T) :
    0 < odds G u z i A := by unfold odds; positivity

theorem gas_insert (G : Net T) (u z : ℝ) (i : T) {A : Finset T} (hi : i ∉ A) :
    gas G u z (insert i A) = odds G u z i A * gas G u z A := by
  unfold gas odds
  rw [card_insert_of_notMem hi,edges_add G i A hi,pow_succ,pow_add]
  ring

theorem odds_mono (G : Net T) (hu : 0 ≤ u) (hz : 0 < z) (i : T) :
    Monotone (odds G u z i) := by
  intro A B h
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith : 1 ≤ 1+u)
    (card_le_card (inter_subset_inter (Subset.refl (G.adj i)) h))) hz.le

theorem gas_lattice (G : Net T) (hu : 0 ≤ u) (hz : 0 < z) (A B : Finset T) :
    gas G u z A * gas G u z B ≤ gas G u z (A ⊓ B) * gas G u z (A ⊔ B) := by
  change _ ≤ gas G u z (A ∩ B) * gas G u z (A ∪ B)
  have step (C D E : Finset T) (h : C ⊆ D) (he : Disjoint E D) :
      gas G u z (E ∪ C) * gas G u z D ≤ gas G u z C * gas G u z (E ∪ D) := by
    induction E using Finset.induction_on with
    | empty => simp
    | @insert i E hi ih =>
      obtain ⟨hid,he'⟩ := disjoint_insert_left.mp he
      have hic : i ∉ C := fun q => hid (h q)
      rw [insert_union,insert_union,gas_insert _ _ _ _ (by simp [hi,hic]),
        gas_insert _ _ _ _ (by simp [hi,hid]),mul_assoc,mul_left_comm (gas G u z C)]
      exact mul_le_mul (odds_mono G hu hz i (union_subset_union (Subset.refl E) h)) (ih he')
        (mul_nonneg (gas_pos _ hu hz _).le (gas_pos _ hu hz _).le) (odds_pos _ hu hz _ _).le
  have h1 : A \ B ∪ (A ∩ B) = A := by ext; simp; tauto
  have h2 : A \ B ∪ B = A ∪ B := by ext; simp
  simpa only [h1,h2] using step (A ∩ B) B (A \ B) inter_subset_right sdiff_disjoint

theorem heat_identity (G : Net T) (hu : 0 ≤ u) (hz : 0 < z)
    {s : Finset T} {i : T} (hmem : i ∈ s) (f : Fn T) (hi : ∀ A, i ∉ A → f (insert i A) = f A) :
    raw s (gas G u z) (f * single i) = raw s (gas G u z) (f * heat G u z i) := by
  let F := fun A => gas G u z A * (f A * (single i A - heat G u z i A))
  have step (A : Finset T) (ha : i ∉ A) : F A + F (insert i A) = 0 := by
    have hin : G.adj i ∩ insert i A = G.adj i ∩ A := by
      ext j
      by_cases h : j = i
      · simp [h,G.loop]
      · simp [h]
    have ho : odds G u z i (insert i A) = odds G u z i A := by simp [odds,hin]
    have hp := odds_pos G hu hz i A
    unfold F heat
    rw [gas_insert G u z i ha,ho,hi _ ha]
    simp [single,hit,ha]
    field_simp
    ring
  have he : (∑ A ∈ s.powerset with i ∈ A, F A) = ∑ A ∈ s.powerset with i ∉ A, F (insert i A) := by
    symm
    exact sum_bij' (fun A _ => insert i A) (fun A _ => A.erase i)
      (fun A h => mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hmem
        (mem_powerset.mp (mem_filter.mp h).1)),mem_insert_self _ _⟩)
      (fun A h => mem_filter.mpr ⟨mem_powerset.mpr ((erase_subset _ _).trans
        (mem_powerset.mp (mem_filter.mp h).1)),notMem_erase _ _⟩)
      (fun A h => erase_insert (mem_filter.mp h).2)
      (fun A h => insert_erase (mem_filter.mp h).2) (fun _ _ => rfl)
  have hs : ∑ A ∈ s.powerset, F A = 0 := by
    rw [← sum_filter_add_sum_filter_not _ (fun A => i ∈ A),he,← sum_add_distrib]
    exact sum_eq_zero fun A h => (add_comm _ _).trans (step _ (mem_filter.mp h).2)
  simp only [F,mul_sub,sum_sub_distrib] at hs
  exact sub_eq_zero.mp hs

theorem gas_sum_pos (G : Net T) (hu : 0 ≤ u) (hz : 0 < z) (s : Finset T) :
    0 < ∑ A ∈ s.powerset, gas G u z A :=
  sum_pos (fun A _ => gas_pos G hu hz A) ⟨∅,mem_powerset.mpr (empty_subset _)⟩

theorem box_fkg (G : Net T) (hu : 0 ≤ u) (hz : 0 < z)
    {s t : Finset T} (hst : s ⊆ t) {f g : Fn T} (hf : Monotone f) (hg : Monotone g)
    (hf0 : 0 ≤ f) (hg0 : 0 ≤ g) :
    mean s (gas G u z) f * mean t (gas G u z) g ≤ mean t (gas G u z) (f*g) := by
  let W := gas G u z
  have hw : 0 ≤ W := fun A => (gas_pos G hu hz A).le
  have h := four_functions_theorem (W*f) (W*g) W (W*(f*g)) (mul_nonneg hw hf0)
    (mul_nonneg hw hg0) hw (mul_nonneg hw (mul_nonneg hf0 hg0))
    (fun A B => by
      simp only [Pi.mul_apply]
      rw [mul_mul_mul_comm,← mul_assoc (W (A ⊓ B))]
      exact mul_le_mul (gas_lattice G hu hz A B)
        (mul_le_mul (hf le_sup_left) (hg le_sup_right) (hg0 _) (hf0 _))
        (mul_nonneg (hf0 _) (hg0 _)) (mul_nonneg (hw _) (hw _))) s.powerset t.powerset
  have hi : s.powerset ⊼ t.powerset ⊆ s.powerset := by
    intro C hc
    obtain ⟨A,ha,B,_,rfl⟩ := mem_infs.mp hc
    exact mem_powerset.mpr (le_trans inf_le_left (mem_powerset.mp ha))
  have hj : s.powerset ⊻ t.powerset ⊆ t.powerset := by
    intro C hc
    obtain ⟨A,ha,B,hb,rfl⟩ := mem_sups.mp hc
    exact mem_powerset.mpr (sup_le ((mem_powerset.mp ha).trans hst) (mem_powerset.mp hb))
  unfold mean
  rw [div_mul_div_comm,div_le_iff₀ (mul_pos (gas_sum_pos G hu hz s) (gas_sum_pos G hu hz t)),
    mul_comm (∑ A ∈ s.powerset, _), ← mul_assoc, div_mul_cancel₀ _ (gas_sum_pos G hu hz t).ne',
    mul_comm (raw t _ _)]
  exact h.trans (mul_le_mul (sum_le_sum_of_subset_of_nonneg hi fun A _ _ => hw A)
    (sum_le_sum_of_subset_of_nonneg hj fun A _ _ => mul_nonneg (hw _) (mul_nonneg (hf0 _) (hg0 _)))
    (sum_nonneg fun _ _ => mul_nonneg (hw _) (mul_nonneg (hf0 _) (hg0 _)))
    (gas_sum_pos G hu hz s).le)

end Spin

#print axioms Spin.gas_pos
#print axioms Spin.odds_pos
#print axioms Spin.gas_insert
#print axioms Spin.odds_mono
#print axioms Spin.gas_lattice
#print axioms Spin.heat_identity
#print axioms Spin.gas_sum_pos
#print axioms Spin.box_fkg
