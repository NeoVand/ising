import ZeroCoverCost
noncomputable section
namespace FieldParity.Local.Zero
open Finset IsingCover Real Filter Topology IsingWind.Flat
open scoped Classical
variable {V E : Type} [DecidableEq V]

open FieldTower FieldGlue.Box WindingBand IsingBand IsingTower
open TilePressure (axis)
variable {κ h a b d : ℝ} {n : ℕ}

def rect_bound (κ h d : ℝ) :=
  ∀ c : ℝ, 0 < c → c < d → ∀ᶠ n in atTop, rectangle κ h c n

theorem upper_rate (hk : 0 < κ) (hd : 0 < d) (H : rect_bound κ h d) (ha : a < d) :
    ∀ᶠ n in atTop, base κ h n - FieldTower.bulk κ h ≤ scale a n := by
  obtain ⟨c,hc,hc'⟩ := exists_between (max_lt hd ha)
  obtain ⟨h₀,h₁⟩ := max_lt_iff.mp hc
  filter_upwards [pressure_of_rectangle hk h₀ (H c h₀ hc'),
    absorb (C:=6*exp 1) h₁ 0,eventually_ge_atTop (1:ℕ)] with n hn ht hn'
  apply hn.trans
  apply (div_le_self (by positivity) (by exact_mod_cast hn' : (1:ℝ) ≤ n)).trans
  apply le_trans _ ht
  rw [scale,pow_zero,mul_one,mul_assoc,←exp_add]
  exact le_of_eq (by ring_nf)

theorem gap_of_rectangle (hk : 0 < κ) (hh : 0 ≤ h)
    (hd : 0 < d) (H : rect_bound κ h d) (ha : a < d) :
    ∀ᶠ n in atTop, ∀ [NeZero n] {e : Grid n} {l : ℝ} {S : Spectrum n},
      Data κ h e l S → ∀ i ∈ S.modes, S.val i ≤ exp (-a) := by
  obtain ⟨c,hc,hc'⟩ := exists_between ha
  filter_upwards [upper_rate hk hd H hc',absorb (C:=8) hc 3,
    eventually_ge_atTop (3:ℕ)] with n hn ht hn'
  intro _ e l S D i hi
  have hw := (field_cost hk hh hn' D i hi).trans
    ((mul_le_mul_of_nonneg_left hn (by positivity : 0 ≤ 8*(n:ℝ)^3)).trans ht)
  rw [scale,mul_comm,exp_nat_mul] at hw
  by_contra! h
  exact hw.not_gt (pow_lt_pow_left₀ h (exp_pos _).le (by omega))

theorem limit_of_rectangle (hk : 0 < κ) (hh : 0 ≤ h)
    (hd : 0 < d) (H : rect_bound κ h d) (ho : obstructs κ h d) :
    Tendsto (fun n : ℕ => -log (base κ h n - FieldTower.bulk κ h)/n) atTop (𝓝 d) :=
  (show Rate (fun n => base κ h n - FieldTower.bulk κ h) d from
    ⟨fun _ ha => upper_rate hk hd H ha,fun _ hb => field_lower hk hh ho hb⟩).limit

end FieldParity.Local.Zero
#print axioms FieldParity.Local.Zero.upper_rate
#print axioms FieldParity.Local.Zero.gap_of_rectangle
#print axioms FieldParity.Local.Zero.limit_of_rectangle
