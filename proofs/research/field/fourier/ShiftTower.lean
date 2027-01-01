import ShiftInvert

/-!
Input = estimates of finite cover ratios only. The scale constraints
on L require a maximal value exp(-m n). No spectral assumptions are made.
-/
open Finset Spin IsingBand FieldBand Filter Real
noncomputable section
namespace WindingBand

variable {n : ℕ} [NeZero n] {κ h : ℝ} {e : Grid n} {lam : ℝ}
  {S : Spectrum n} {L : Mom n → ℝ} {a b m : ℝ}

theorem Data.first (H : Data κ h e lam S) :
    FieldTower.flux ((n:ℝ)^3) (FieldTower.base κ h n) (FieldTower.first κ h n)
      = deficit κ h n (0:Mom n) := by
  have hn : 0 < (n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have hz (t) : 0 < periodicZ (Mat n κ h) t := by
    rw [H.Z]
    exact mul_pos (pow_pos H.pos t) (by linarith [S.trace_nonneg t])
  simp only [FieldTower.flux,FieldTower.base,FieldTower.first,TransferBridge.base,
    TransferBridge.first,NeZero.ne n, ↓reduceDIte,deficit,zero_add,unshifted,
    cubePressure,IsingShort.longPressure]
  let z := periodicZ (Mat n κ h)
  change 1 - exp (-(2*(n:ℝ)^3*(log (z n)/(n:ℝ)^3 - log (z (2*n))/(2*(n:ℝ)^3)))) =
    1 - z (2*n)/(z n)^2
  have he : -(2*(n:ℝ)^3*(log (z n)/(n:ℝ)^3 - log (z (2*n))/(2*(n:ℝ)^3))) =
      log (z (2*n)/(z n)^2) := by
    rw [log_div (hz _).ne' (pow_pos (hz _) 2).ne', log_pow]
    push_cast
    field_simp
    ring
  rw [he, exp_log (div_pos (hz _) (pow_pos (hz _) 2))]

/-- The two rectangular unshifted observations and the two lengths on
a common square layer. The angular approximation itself may be supplied
by any method. -/
structure FourBoxes (κ h m b : ℝ) (e : Grid n) (L : Mom n → ℝ) : Prop where
  band : ∀ q, 0 ≤ L q ∧ L q ≤ rate m n
  axis : ∃ q, L q = rate m n
  depth : Matches κ h e n L (rate b n)
  twice : Matches κ h e (2*n) (fun q => (L q)^2) ((rate b n)^2)
  rect : |FieldTower.flux (2*(n:ℝ)^3) (FieldTower.first κ h n) (FieldTower.second κ h n)
    - 4*(∑ q, L q)| ≤ rate b n
  wide : |FieldTower.flux (4*(n:ℝ)^3) (FieldTower.second κ h n) (FieldTower.base κ h (2*n))
    - 8*(∑ q, L q)| ≤ rate b n

theorem FourBoxes.fit (H : Data κ h e lam S) (B : FourBoxes κ h m b e L)
    (hb : m ≤ b) (hs : 9*(n:ℝ)^2*rate m n ≤ rate a n) :
    FieldTower.Fit ((n:ℝ)^3) (FieldTower.base κ h n) (FieldTower.first κ h n)
      (FieldTower.second κ h n) (FieldTower.base κ h (2*n))
      (∑ q, L q) (rate a n) (rate b n) := by
  have h0 := B.depth.zero
  rw [← H.first] at h0
  have hi : rate b n ≤ ∑ q, L q := by
    obtain ⟨q,hq⟩ := B.axis
    refine (rate_anti hb n).trans ?_
    rw [← hq]
    exact single_le_sum (f:=L) (fun i _ => (B.band i).1) (mem_univ q)
  have hj : ∑ q, L q ≤ (n:ℝ)^2 * rate m n := by
    refine (sum_le_sum (s:=univ) (fun i _ => (B.band i).2)).trans ?_
    simp [Mom,sq]
  have hk : 9*(∑ q, L q) ≤ rate a n := by linarith
  have hp := rate_pos b n
  exact ⟨by constructor <;> linarith only [abs_le.mp h0,hi,hk,hp],
    by constructor <;> linarith only [abs_le.mp B.rect,hi,hk,hp],
    by constructor <;> linarith only [abs_le.mp B.wide,hi,hk,hp],
    h0,B.rect,B.wide⟩

/-- An enumeration at each nonempty section size. -/
abbrev Grids := ∀ k : ℕ, ∀ [NeZero k], Grid k

/-- Existence of complete compatible spectral data for all sufficiently
large sections, uniformly without a smallness restriction. -/
theorem families (hκ : 0 < κ) (h : ℝ) (E : Grids) :
    ∃ (s : ∀ k, Spectrum k) (l : ℕ → ℝ), ∀ k, ∀ [NeZero k], 3 ≤ k →
      Data κ h (E k) (l k) (s k) := by
  suffices hs : ∀ k, ∃ (s : Spectrum k) (l : ℝ), ∀ [NeZero k], 3 ≤ k →
      Data κ h (E k) l s by
    choose s l hd using hs
    exact ⟨s,l,hd⟩
  intro k
  by_cases hk : 3 ≤ k
  · let _ : NeZero k := ⟨by omega⟩
    obtain ⟨l,s,hd⟩ := data_exists hk hκ h (E k)
    exact ⟨s,l,fun _ => hd⟩
  · let S : Spectrum k :=
      ⟨Mom k,univ,id,fun _ => 0, fun _ _ => le_rfl, id,
        fun _ => mem_univ _, fun _ => rfl,fun _ _ => le_rfl⟩
    exact ⟨S,0,fun h3 => (hk h3).elim⟩
end WindingBand
#print axioms WindingBand.Data.first
#print axioms WindingBand.FourBoxes.fit
#print axioms WindingBand.families
