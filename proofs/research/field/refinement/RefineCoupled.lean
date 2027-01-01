import RefineSharpness

/-! An optional extra lower bound uses the same upper Perron endpoint in
both moments. This requires tracking how the centered subtraction moves
when the Perron power changes, especially at zero momentum. -/
noncomputable section
open Real Finset FieldBand IsingBand
namespace MomentInterval
variable {a s t d r : ℝ}

def paired (s t : ℝ) := if 0 < s then sharp s t else 0

theorem paired_scalar (ha : 0 ≤ a) (ha' : a ≤ 1)
    (ht : t ≤ a*s) (hr : t ≤ a^2+(s-a)^2)
    (hd : d = 0 ∨ d = 1) (hp : 0 < r) (hu : r ≤ 1) :
    paired (r*(s+d)-d) (max 0 (r^2*(t+d)-d)) ≤ r*a := by
  let y := r*(s+d)-d
  let z := r^2*(t+d)-d
  have hm : 0 ≤ r*a := mul_nonneg hp.le ha
  have hb : r*a ≤ r := mul_le_of_le_one_right hp.le ha'
  have he : z ≤ r*a*y := by
    have ht' := mul_le_mul_of_nonneg_left ht (sq_nonneg r)
    unfold z y
    rcases hd with rfl|rfl
    · linarith only [ht']
    · nlinarith only [ht',mul_nonneg (sub_nonneg.mpr hu)
        (show 0 ≤ 1+r-r*a by linarith)]
  change paired y (max 0 z) ≤ _
  unfold paired
  split
  · rename_i hy
    have hi : max 0 z ≤ r*a*y := max_le (mul_nonneg hm hy.le) he
    rw [sharp]
    split
    · rename_i hq
      have hmid : 0 ≤ 2*(r*a)-y :=
        nonneg_of_mul_nonneg_right (by nlinarith only [hi,hq]) hy
      have hw : z ≤ (r*a)^2+(y-r*a)^2 := by
        have hr' := mul_le_mul_of_nonneg_left hr (sq_nonneg r)
        have h' : 0 ≤ r-(y-r*a) := by linarith
        have hk := mul_nonneg (sub_nonneg.mpr hu) h'
        unfold y at hk ⊢
        unfold z
        rcases hd with rfl|rfl
        · linarith only [hr']
        · linarith only [hr',hk]
      have hw' : max 0 z ≤ (r*a)^2+(y-r*a)^2 := max_le (by positivity) hw
      have hl : √(2*max 0 z-y^2) ≤ 2*(r*a)-y :=
        sqrt_le_iff.mpr ⟨hmid,by nlinarith only [hw']⟩
      rw [quad]
      linarith
    · exact (div_le_iff₀ hy).mpr hi
  · exact hm

variable {n : ℕ} [NeZero n]
def coupled (z : Traces n) (q : Mom n) :=
  paired (sPlus z (hi (z 0 (4*n))) q) (tMinus z q)

theorem coupled_sector (S : Spectrum n) {lam : ℝ} (hlam : 0 < lam)
    (hv : ∀ i ∈ S.modes, S.val i ≤ 1) (q : Mom n) :
    coupled (Z S lam) q ≤ S.rho q^n := by
  let U := hi (Z S lam 0 (4*n))
  have hu : lam^n ≤ U := (tightened S hlam hv).2.2.2.1
  have hx := pow_pos hlam n
  have hp := hx.trans_le hu
  have hratio := (div_le_one hp).mpr hu
  have ha : 0 ≤ S.rho q^n := pow_nonneg (S.nonneg _ (S.pick_mem q)) _
  have hi' : S.rho q^n ≤ 1 :=
    pow_le_one₀ (S.nonneg _ (S.pick_mem q)) (hv _ (S.pick_mem q))
  have he := paired_scalar ha hi' (FieldBand.bound S q) (sector_remainder S q)
    (d := delta q) (by unfold delta;split <;> simp) (div_pos hx hp) hratio
  have hz : Z S lam q (2*n) = (lam^n)^2*(moment S q (2*n)+delta q) := by
    rw [Z,mul_comm 2 n,pow_mul]
  apply le_trans _ (mul_le_of_le_one_left ha hratio)
  unfold coupled sPlus tMinus tLower
  rw [hz]
  simpa only [div_pow,div_mul_eq_mul_div,U,Z] using he

end MomentInterval
#print axioms MomentInterval.paired_scalar
#print axioms MomentInterval.coupled_sector

