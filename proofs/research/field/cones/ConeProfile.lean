import ConeFinite

/-! Charge each candidate window the total of its exponential cut
profiles. This single charge controls both transverse cuts and volume. -/
noncomputable section
open Finset Real
open scoped Classical
namespace ConeMass
variable {V : Type} {H : Chart V (ℤ × ℤ)} {D : Finset V} {S : Finset ℤ}
  {c : ℝ} {l A C : ℕ} {t : ℤ}

def kernel (c : ℝ) (j : ℤ) := exp (-c * |(j:ℝ)|)
def Ksum (c : ℝ) := ∑' j, kernel c j
def profile (H : Chart V (ℤ × ℤ)) (c : ℝ) (D : Finset V) (s : ℤ) :=
  ∑ v ∈ D, kernel c (H.height v - s)
def window (l : ℕ) (t : ℤ) := Icc (t-3*l) (t+3*l)
def charge (H : Chart V (ℤ × ℤ)) (c : ℝ) (D : Finset V) (l : ℕ) (t : ℤ) :=
  ∑ s ∈ window l t, profile H c D s

theorem summable (hc : 0 < c) : Summable (kernel c) := by
  have hn := Real.summable_exp_nat_mul_iff.mpr (neg_lt_zero.mpr hc)
  apply summable_int_iff_summable_nat_and_neg.mpr
  constructor <;> simpa [kernel,mul_comm (-c)] using hn

theorem profile_bound (hc : 0 < c) :
    (∑ s ∈ S, profile H c D s) ≤ D.card * Ksum c := by
  unfold profile
  rw [sum_comm]
  have h (v : V) : ∑ s ∈ S, kernel c (H.height v-s) ≤ Ksum c := by
    have hi : Set.InjOn (fun s : ℤ => H.height v - s) S :=
      fun a _ b _ he => sub_right_injective he
    have he := sum_image (f:=kernel c) hi
    exact he.ge.trans ((summable hc).sum_le_tsum _ (fun i _ => exp_nonneg _))
  simpa using sum_le_sum (s:=D) (fun v _ => h v)

theorem profile_nonneg (H : Chart V (ℤ × ℤ)) (c : ℝ) (D : Finset V) (s : ℤ) :
    0 ≤ profile H c D s := sum_nonneg fun _ _ => exp_nonneg _

theorem charge_nonneg (H : Chart V (ℤ × ℤ)) (c : ℝ) (D : Finset V) (l : ℕ) (t : ℤ) :
    0 ≤ charge H c D l t := sum_nonneg fun _ _ => profile_nonneg _ _ _ _

theorem charge_bound (hc : 0 < c) (hs : Set.PairwiseDisjoint (S:Set ℤ) (window l)) :
    (∑ t ∈ S, charge H c D l t) ≤ D.card * Ksum c := by
  unfold charge
  rw [←sum_biUnion hs]
  exact profile_bound hc

theorem sites (H : Chart V (ℤ × ℤ)) (c : ℝ) (D : Finset V) (l : ℕ) (t : ℤ) :
    ((D.filter fun v => H.height v ∈ window l t).card:ℝ) ≤ charge H c D l t := by
  unfold charge profile
  rw [sum_comm,←sum_boole]
  refine sum_le_sum fun v _ => ?_
  split
  · rename_i hv
    have h := single_le_sum (f:=fun s => kernel c (H.height v-s))
      (fun _ _ => exp_nonneg _) hv
    simpa [kernel] using h
  exact sum_nonneg fun _ _ => exp_nonneg _

structure Admissible (H : Chart V (ℤ × ℤ)) (c : ℝ) (D : Finset V)
    (A l : ℕ) (t : ℤ) : Prop where
  size : (D.filter fun v => H.height v ∈ window l t).card ≤ A*(2*l)
  left : ∃ s ∈ Icc (t-3*l) (t-2*l), profile H c D s ≤ A
  right : ∃ s ∈ Icc (t+2*l) (t+3*l), profile H c D s ≤ A

theorem get_cuts (ha : 0 < A) (hc : charge H c D l t ≤ (A:ℝ)*l) :
    Admissible H c D A l t := by
  have find (I : Finset ℤ) (hi : I ⊆ window l t) (hl : l < I.card) :
      ∃ s ∈ I, profile H c D s ≤ A := by
    by_contra! h
    have hsum : (I.card:ℝ)*A ≤ charge H c D l t := by
      refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hi
        (f:=profile H c D) (fun i _ _ => profile_nonneg _ _ _ i))
      simpa using sum_le_sum (s:=I) (fun i hi => (h i hi).le)
    have h₁ := mul_lt_mul_of_pos_right (Nat.cast_lt (α:=ℝ) |>.mpr hl) (Nat.cast_pos.mpr ha)
    linarith
  constructor
  · have h := (sites H c D l t).trans hc
    have h' : (D.filter fun v => H.height v ∈ window l t).card ≤ A*l := by exact_mod_cast h
    exact h'.trans (Nat.mul_le_mul_left _ (by omega))
  · apply find
    · intro i hi
      simp only [window,mem_Icc] at hi ⊢
      omega
    rw [Int.card_Icc]
    omega
  apply find
  · intro i hi
    simp only [window,mem_Icc] at hi ⊢
    omega
  rw [Int.card_Icc]
  omega

end ConeMass
#print axioms ConeMass.charge_bound
#print axioms ConeMass.sites
#print axioms ConeMass.get_cuts
