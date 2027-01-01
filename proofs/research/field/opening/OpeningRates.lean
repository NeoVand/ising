import OpeningJoin
import Tower

/-! Exponential accounting after the fixed-record opening. The gain
for cone-poor outputs is spent once on the face paths and once on
the polynomial number of coarse records. -/
noncomputable section
open IsingCover IsingCover.Graph FieldParity Finset Real Filter IsingTower
open scoped Classical
namespace Opening

def surcharge (κ L ρ : ℝ) (H : ℕ) :=
  4 * (H:ℝ) * ρ * log (4 * price κ * L^2)

variable {κ L ρ : ℝ} {H W n : ℕ}

theorem paths_cost (hk : 0 < κ) (hL : 1 ≤ L) (hw : (W:ℝ) ≤ ρ*n) :
    (4 * price κ * L^2)^(4*H*W) ≤ exp (surcharge κ L ρ H * n) := by
  have hh : 1 ≤ 4 * price κ * L^2 := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (by norm_num) (price_ge hk)) (one_le_pow₀ hL)
  rw [← exp_log (pow_pos (zero_lt_one.trans_le hh) _),log_pow]
  apply exp_le_exp.mpr
  push_cast
  unfold surcharge
  calc
    _ ≤ 4 * (H:ℝ) * (ρ*n) * log (4 * price κ * L^2) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hw (by positivity))
        (log_nonneg hh)
    _ = _ := by ring

variable (V E X Y : Type) [Fintype V] [Fintype E] [DecidableEq V]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [PseudoMetricSpace Y]

structure Entry (κ D L ρ C m c : ℝ) (H n : ℕ) where
  G : Graph V E
  f : Mask E
  p : V → X
  z : V → ℤ
  d : E → X
  P : AddSubgroup X
  t : V → Y
  w : X
  u : V
  v : V
  I : Finset (StateOn E)
  τ : Finset V → ℝ
  σ : Finset V → ℝ
  s : ℤ
  r : ℝ
  γ : ℝ
  B : ℝ
  k : ℕ
  cap : ℕ
  W : ℕ
  width : (W:ℝ) ≤ ρ*n
  packet : Packet G f p z d P t w u v I τ σ n s r γ B D L k cap H W
  few : (∑ a ∈ target G u v packet.blocked (fun A => (tips p z B A).card < k + 2*s.toNat),
    weight G κ σ u a) ≤ C * exp (-(m+c)*((n:ℝ)-1))

variable {V E X Y} {D C m c : ℝ}

def Entry.exceptional (R : Entry V E X Y κ D L ρ C m c H n) :=
  ∑ b ∈ bad R.G R.f R.p R.z R.d R.w R.u R.I n R.r R.γ R.B R.k R.cap,
    weight R.G κ R.τ R.u b

def prefactor (κ D C m c : ℝ) (H : ℕ) := price κ^H * D^2 * C * exp (m+c)

theorem Entry.exponential (R : Entry V E X Y κ D L ρ C m c H n)
    (hk : 0 < κ) (hL : 1 ≤ L) (hC : 0 ≤ C) :
    R.exceptional ≤ prefactor κ D C m c H * scale (m+c-surcharge κ L ρ H) n := by
  have hp : 0 ≤ price κ := zero_le_one.trans (price_ge hk)
  have hb := R.packet.charge hk hL
  apply hb.trans
  apply (mul_le_mul_of_nonneg_left R.few (by positivity)).trans
  have hw := paths_cost (H := H) hk hL R.width
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hw
    (by positivity : 0 ≤ price κ^H * D^2)) (by positivity : 0 ≤ C*exp (-(m+c)*((n:ℝ)-1)))).trans
  unfold scale prefactor
  have he : exp (surcharge κ L ρ H * n) * exp (-(m+c)*((n:ℝ)-1)) =
      exp (m+c) * exp (-(m+c-surcharge κ L ρ H)*n) := by
    rw [← exp_add,← exp_add]
    congr 1
    ring
  exact le_of_eq (by linear_combination (price κ^H * D^2 * C) * he)

end Opening
#print axioms Opening.paths_cost
#print axioms Opening.Entry.exponential
