import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod

/-!
# Radial bands from approximate exits

Choose samples at every grid level of a continuous radial coordinate
on one connected piece. Each sample has an exit towards one of finitely
many ports. The exits need not be connected to each other. At most two
bands per port can be missed. After trimming, the bands are separated.
-/

noncomputable section
open Finset
open scoped Classical
namespace IsingCost

namespace Bands

/-- An ideal crossing furnished by an exit towards a port at level r j. -/
def Hit (h : ℝ) (M : ℕ) (r : ℕ → ℝ) (i : ℕ) :=
  ∃ j ≤ M, (j ≤ i ∧ (i+1:ℝ)*h ≤ r j) ∨ (i < j ∧ r j ≤ (i:ℝ)*h)

/-- Among three missed bands, the exits of the lower samples of the
first and third have strictly ordered port levels. -/
theorem miss_order {M i j k : ℕ} {h : ℝ} (hh : 0 ≤ h) {r : ℕ → ℝ}
    (hk : k < M) (hij : i < j) (hjk : j < k)
    (mi : ¬ Hit h M r i) (mj : ¬ Hit h M r j) : r i < r k := by
  have h₁ : r i < (i+1:ℝ)*h := lt_of_not_ge fun he => mi ⟨i,by omega,.inl ⟨le_rfl,he⟩⟩
  have h₂ : (j:ℝ)*h < r k := lt_of_not_ge fun he => mj ⟨k,by omega,.inr ⟨hjk,he⟩⟩
  have h₃ : (i:ℝ)+1 ≤ j := by exact_mod_cast hij
  exact (h₁.trans_le (mul_le_mul_of_nonneg_right h₃ hh)).trans h₂

theorem hit_count {h : ℝ} (hh : 0 ≤ h) (M : ℕ) {r : ℕ → ℝ} {F : Finset ℝ}
    (hr : ∀ j ≤ M, r j ∈ F) :
    M ≤ ((range M).filter (Hit h M r)).card + 2 * F.card := by
  let T := (range M).filter fun i => ¬ Hit h M r i
  let later := fun i => decide (∃ j ∈ T, j < i ∧ r j = r i)
  let code := fun i => (r i,later i)
  have inj (i : ℕ) (hi : i ∈ T) (j : ℕ) (hj : j ∈ T) (hij : i < j)
      (he : code i = code j) : False := by
    have hr' : r i = r j := congrArg Prod.fst he
    have hj' : later j = true := by
      exact decide_eq_true ⟨i,hi,hij,hr'⟩
    have hi' := (show later i = later j from congrArg Prod.snd he).trans hj'
    obtain ⟨k,hk,hki,he'⟩ := of_decide_eq_true hi'
    have ht := miss_order hh (mem_range.mp (mem_filter.mp hj).1) hki hij
      (mem_filter.mp hk).2 (mem_filter.mp hi).2
    exact ht.ne (he'.trans hr')
  have hi : Set.InjOn code (T : Set ℕ) := by
    intro i hi j hj he
    rcases lt_trichotomy i j with h|h|h
    · exact False.elim (inj _ hi _ hj h he)
    · exact h
    · exact False.elim (inj _ hj _ hi h he.symm)
  have hsub : Set.MapsTo code (T : Set ℕ) ((Finset.product F (univ : Finset Bool)) : Set (ℝ × Bool)) := by
    intro i hi
    change code i ∈ Finset.product F (univ : Finset Bool)
    exact mem_product.mpr ⟨hr i (mem_range.mp (mem_filter.mp hi).1).le,mem_univ _⟩
  have hc := card_le_card_of_injOn code hsub hi
  change T.card ≤ ((F ×ˢ univ) : Finset (ℝ × Bool)).card at hc
  rw [card_product,card_univ,Fintype.card_bool] at hc
  have ht : ((range M).filter (Hit h M r)).card + T.card = M := by
    simpa only [card_range,T] using card_filter_add_card_filter_not
      (s:=range M) (Hit h M r)
  omega

/-- Bands meeting a port level are omitted. Thus the retained bands
stay away from every other piece, even when a port is visited repeatedly. -/
def Safe (h : ℝ) (F : Finset ℝ) (i : ℕ) :=
  ∀ t ∈ F, t < (i:ℝ)*h ∨ (i+1:ℝ)*h < t

theorem safe_count {h : ℝ} (hh : 0 < h) (F : Finset ℝ) (J : Finset ℕ) :
    J.card ≤ (J.filter (Safe h F)).card + 2*F.card := by
  let T := J.filter fun i => ¬ Safe h F i
  have hw (i : T) : ∃ t ∈ F, (i.1:ℝ)*h ≤ t ∧ t ≤ (i.1+1:ℝ)*h := by
    have hn := (mem_filter.mp i.2).2
    unfold Safe at hn
    push Not at hn
    exact hn
  choose r hr ha hb using hw
  let b := fun i : T => decide (i.1 % 2 = 1)
  let code : T → ↥(F.product (univ : Finset Bool)) := fun i =>
    ⟨(r i,b i),mem_product.mpr ⟨hr i,mem_univ _⟩⟩
  have hi : Function.Injective code := by
    intro i j he
    have he₁ : r i = r j := congrArg (fun p => p.1.1) he
    have he₂ : b i = b j := congrArg (fun p => p.1.2) he
    have hl : (j.1:ℝ) ≤ (i.1:ℝ)+1 := by
      apply le_of_mul_le_mul_right _ hh
      linarith [ha j,hb i]
    have hu : (i.1:ℝ) ≤ (j.1:ℝ)+1 := by
      apply le_of_mul_le_mul_right _ hh
      linarith [ha i,hb j]
    have h₁ : j.1 ≤ i.1+1 := by exact_mod_cast hl
    have h₂ : i.1 ≤ j.1+1 := by exact_mod_cast hu
    have h₃ : i.1 % 2 = 1 ↔ j.1 % 2 = 1 := by simpa [b] using he₂
    apply Subtype.ext
    omega
  have hc : T.card ≤ ((F ×ˢ univ) : Finset (ℝ × Bool)).card :=
    card_le_card_of_injective hi
  rw [card_product,card_univ,Fintype.card_bool] at hc
  have ht : (J.filter (Safe h F)).card + T.card = J.card :=
    card_filter_add_card_filter_not _
  omega

def lo (h u : ℝ) (i : ℕ) := (i:ℝ)*h + 2*u
def hi (h u : ℝ) (i : ℕ) := ((i:ℝ)+1)*h - 2*u

theorem width (h u : ℝ) (i : ℕ) : hi h u i - lo h u i = h - 4*u := by
  unfold lo hi
  ring

theorem separated {h u x y : ℝ} (hh : 0 ≤ h) {i j : ℕ} (hij : i < j)
    (hx : x ≤ hi h u i + u) (hy : lo h u j - u ≤ y) : 2*u ≤ y-x := by
  have hn : (i:ℝ)+1 ≤ j := by exact_mod_cast hij
  unfold hi at hx
  unfold lo at hy
  linarith [mul_le_mul_of_nonneg_right hn hh]

/-- An actual path with level uncertainty u at both ends still brackets
both trimmed thresholds. -/
theorem bracket {i j : ℕ} {h u a b r : ℝ} (hh : 0 ≤ h) (hu : 0 ≤ u)
    (ha : |a - (j:ℝ)*h| ≤ u) (hb : |b-r| ≤ u)
    (ht : (j ≤ i ∧ (i+1:ℝ)*h ≤ r) ∨ (i < j ∧ r ≤ (i:ℝ)*h)) :
    (a ≤ lo h u i ∧ hi h u i ≤ b) ∨ (b ≤ lo h u i ∧ hi h u i ≤ a) := by
  unfold hi lo
  rcases ht with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
  · have he : (j:ℝ) ≤ i := by exact_mod_cast h₁
    left
    constructor <;> linarith [(abs_le.mp ha).2,(abs_le.mp hb).1,mul_le_mul_of_nonneg_right he hh]
  · have he : (i:ℝ)+1 ≤ j := by exact_mod_cast h₁
    right
    constructor <;> linarith [(abs_le.mp ha).1,(abs_le.mp hb).2,mul_le_mul_of_nonneg_right he hh]

/-- Number of bands and positive collar can be chosen after the number
of ports is known. They are independent of lattice spacing. -/
theorem parameters {D ε : ℝ} (hd : 0 < D) (he : 0 < ε) (B : ℕ) :
    ∃ M : ℕ, ∃ h u : ℝ, 0 < h ∧ 0 < u ∧ 4*u < h ∧ M*h = D ∧
      4*B*h + 4*M*u < ε := by
  obtain ⟨M,hM⟩ := exists_nat_gt (8*(B:ℝ)*D/ε)
  have hm : 0 < (M:ℝ) := lt_of_le_of_lt (by positivity) hM
  let h := D/M
  let u := min (h/8) (ε/(16*M))
  have hh : 0 < h := by unfold h; positivity
  have hu : 0 < u := by unfold u; positivity
  have heq : (M:ℝ)*h = D := by unfold h; field_simp
  refine ⟨M,h,u,hh,hu,?_,heq,?_⟩
  · have ht : u ≤ h/8 := min_le_left _ _
    linarith
  have hb : 4*B*h < ε/2 := by
    unfold h
    rw [← mul_div_assoc,div_lt_iff₀ hm]
    linarith [(div_lt_iff₀ he).mp hM]
  have hk : u ≤ ε/(16*M) := min_le_right _ _
  linarith [(le_div_iff₀ (by positivity : (0:ℝ)<16*M)).mp hk]

theorem charge {M : ℕ} {h u D ε : ℝ} {F : Finset ℝ} {r : ℕ → ℝ}
    (hh : 0 < h) (hu : 0 < u) (hD : M*h = D)
    (he : 4*F.card*h + 4*M*u < ε) (hr : ∀ j ≤ M, r j ∈ F) :
    D-ε < (((range M).filter (Hit h M r)).filter (Safe h F)).card * (h-4*u) := by
  let J := (range M).filter (Hit h M r)
  let n := (J.filter (Safe h F)).card
  have ha : M ≤ n + 4*F.card := by
    have ht : M ≤ J.card + 2*F.card := hit_count hh.le M hr
    have hu : J.card ≤ n + 2*F.card := safe_count hh F J
    omega
  have hc : (M:ℝ) ≤ (n:ℝ) + 4*F.card := by exact_mod_cast ha
  have hn : n ≤ M := (card_filter_le _ _).trans ((card_filter_le _ _).trans_eq (card_range _))
  have hn' : (n:ℝ) ≤ M := by exact_mod_cast hn
  change D-ε < (n:ℝ)*(h-4*u)
  linarith [mul_le_mul_of_nonneg_right hc hh.le,mul_le_mul_of_nonneg_right hn' hu.le]


/-- The exact target levels all occur on a connected piece. -/
theorem sample {B : Type*} [MetricSpace B] {P : Set B} (hc : IsPreconnected P)
    {p q : B} (hp : p ∈ P) (hq : q ∈ P) {M : ℕ} {h : ℝ}
    (hh : 0 < h) (he : M*h = dist p q) (j : ℕ) (hj : j ≤ M) :
    ∃ z ∈ P, dist p z = (j:ℝ)*h := by
  apply hc.intermediate_value hp hq
    (show ContinuousOn (fun x => dist p x) P from (continuous_const.dist continuous_id).continuousOn)
  change _ ∈ Set.Icc (dist p p) (dist p q)
  rw [dist_self,← he]
  exact ⟨by positivity,mul_le_mul_of_nonneg_right (by exact_mod_cast hj) hh.le⟩

end Bands
end IsingCost

#print axioms IsingCost.Bands.miss_order
#print axioms IsingCost.Bands.hit_count
#print axioms IsingCost.Bands.width
#print axioms IsingCost.Bands.separated
#print axioms IsingCost.Bands.bracket
#print axioms IsingCost.Bands.parameters
#print axioms IsingCost.Bands.charge
#print axioms IsingCost.Bands.sample
#print axioms IsingCost.Bands.safe_count
