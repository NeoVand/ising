import ShiftTower

/-!
A reduction for all K > 0 and all h. The only asymptotic assumptions
in 'from_deficits' concern finite partition sums and a proposed array L.
In applications L is the truncated principal term on the momentum grid.
-/
open Finset Spin IsingBand FieldBand Filter Real
noncomputable section
open scoped Classical
namespace WindingBand

variable {κ h a b m : ℝ} {E : Grids} {L : ∀ n, Mom n → ℝ}
  {s : ∀ n, Spectrum n} {l : ℕ → ℝ}

def Input (κ h m b : ℝ) (E : Grids) (L : ∀ n, Mom n → ℝ) : Prop :=
  ∀ᶠ n : ℕ in atTop, ∀ [NeZero n], FourBoxes κ h m b (E n) (L n)

theorem derived (ha : 0 < a) (ham : a < m) (hmb : m < b) (hb : b < 2*a)
    (B : Input κ h m b E L)
    (H : ∀ n, ∀ [NeZero n], 3 ≤ n → Data κ h (E n) (l n) (s n)) :
    FieldTower.Rings κ h a b (fun n => ∑ q, L n q) ∧
    (∀ᶠ n : ℕ in atTop, ∀ q, |FieldBand.moment (s n) q n - L n q| ≤ rate b n) ∧
    (∀ᶠ n : ℕ in atTop, ∀ q, |FieldBand.moment (s n) q (2*n) - (L n q)^2| ≤ (rate b n)^2) := by
  have hsmall : ∀ᶠ n in atTop, rate a n ≤ 1/4 :=
    (IsingTower.vanishes ha).eventually (ge_mem_nhds (by norm_num))
  have hs : ∀ᶠ n : ℕ in atTop, 9*(n:ℝ)^2*rate m n ≤ rate a n :=
    IsingTower.absorb ham 2
  have hsq : ∀ᶠ n : ℕ in atTop, 80*(rate a n)^2 ≤ rate b n := by
    filter_upwards [IsingTower.absorb (C:=80) hb 0] with n hn
    rw [pow_zero,mul_one,(FieldTower.square a n).2] at hn
    exact hn
  rw [FieldTower.Rings,← eventually_and,← eventually_and]
  filter_upwards [eventually_ge_atTop 3,B,hsmall,hs,hsq] with n hn hB hu hv hr
  let _ : NeZero n := ⟨by omega⟩
  have hdata := H n hn
  have fit := FourBoxes.fit hdata hB hmb.le hv
  have hz := fit.q₀.2
  rw [hdata.first] at hz
  exact ⟨fit,hdata.two_depths hu hz hr (FourBoxes.depth hB) (FourBoxes.twice hB)⟩

/-- The quantitative conclusions share one genuine Perron value and
one list of modes on the physical layer. -/
structure Conclusion (κ h b : ℝ) {n : ℕ} [NeZero n] (e : Grid n) (L : Mom n → ℝ)
    (lam : ℝ) (S : Spectrum n) : Prop where
  data : Data κ h e lam S
  first : ∀ q, |FieldBand.moment S q n - L q| ≤ rate b n
  second : ∀ q, |FieldBand.moment S q (2*n) - (L q)^2| ≤ (rate b n)^2
  leading : ∀ q, |S.rho q ^ n - L q| ≤ rate b n
  omitted : ∀ q, ∑ i ∈ (FieldBand.sector S q).erase (S.pick q),
    S.val i ^ n ≤ 2*rate b n
  cube : |(n:ℝ)^3 * (cubePressure n κ h - FieldTower.bulk κ h) - 3 * ∑ q, L q| ≤
    4 * rate b n
  estimate : |(cylinderPressure n lam - 2*S.band n/(n:ℝ)^3) - FieldTower.bulk κ h| ≤
    8 * rate b n / n

theorem from_deficits (hκ : 0 < κ) (hmb : m < b) (hb : b < 2*m)
    (B : Input κ h m b E L) :
    ∃ (s : ∀ n, Spectrum n) (l : ℕ → ℝ), ∀ᶠ n : ℕ in atTop, ∀ [NeZero n],
      Conclusion κ h b (E n) (L n) (l n) (s n) := by
  obtain ⟨s,l,H⟩ := families hκ h E
  let a := (m+b/2)/2
  have ha : 0 < a := by unfold a; linarith
  have ham : a < m := by unfold a; linarith
  have hb' : b < 2*a := by unfold a; linarith
  obtain ⟨hf,h₁,h₂⟩ := derived ha ham hmb hb' B H
  have ht : ∀ᶠ n : ℕ in atTop, ∀ [NeZero n],
      (n:ℝ)^3*(cubePressure n κ h - cylinderPressure n (l n)) = log (1+(s n).trace n) := by
    filter_upwards [eventually_ge_atTop 3] with n hn
    intro _
    exact (H n hn).pressure
  have hc := FieldTower.from_rings ha hb' hf
  have he := FieldBand.from_moments (cyl:=fun n => cylinderPressure n (l n)) ha hb' hf ht
    (ham.trans hmb).le h₁ h₂
  refine ⟨s,l,?_⟩
  filter_upwards [eventually_ge_atTop 3,h₁,h₂,hc,he] with n hn hu hv h₃ h₄
  intro _
  have hq := fun q => FieldBand.maximal (s n) q (rate_pos b n).le (hu q) (hv q)
  exact ⟨H n hn,hu,hv,fun q => (hq q).1,fun q => (hq q).2,h₃,h₄⟩

end WindingBand
#print axioms WindingBand.derived
#print axioms WindingBand.from_deficits
