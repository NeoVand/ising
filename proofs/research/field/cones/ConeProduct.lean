import ConeBound

/-! Product lower bound through a common spin. A single restriction
preserves the lattice inequality even for fields of both signs. -/
noncomputable section
open Finset IsingCover
open scoped Classical
namespace ConeMass
variable {V E : Type}
def sliceWeight (μ : Spin V → ℝ) (y : V) (b : Bool) (s : Spin V) :=
  if s y = b then μ s else 0

variable [Fintype V]

def moment (μ : Spin V → ℝ) (f : Spin V → ℝ) := ∑ s, μ s * f s

theorem fkg_spin {μ : Spin V → ℝ} (hp : 0 ≤ μ)
    (hl : ∀ s t, μ s*μ t ≤ μ (s ⊓ t) * μ (s ⊔ t)) (x z : V) :
    moment μ (atom x) * moment μ (atom z) ≤
      (∑ s, μ s) * moment μ (fun s => atom x s * atom z s) := by
  let f := fun (u : V) (s : Spin V) => 1 + atom u s
  have h₁ (u) : 0 ≤ f u := by
    intro s
    change 0 ≤ 1 + atom u s
    cases h : s u <;> norm_num [atom,h,spin]
  have h₂ (u) : Monotone (f u) :=
    fun _ _ h => add_le_add le_rfl (mono_atom (h u))
  have h := fkg (f x) (f z) μ hp (h₁ _) (h₁ _) (h₂ _) (h₂ _) hl
  simp only [f,add_mul,mul_add,one_mul,mul_one,sum_add_distrib] at h
  unfold moment
  linarith

theorem pinned_spin {μ : Spin V → ℝ} (hp : 0 ≤ μ)
    (hl : ∀ s t, μ s*μ t ≤ μ (s ⊓ t) * μ (s ⊔ t)) (x y z : V) (b : Bool) :
    moment (sliceWeight μ y b) (atom x) * moment (sliceWeight μ y b) (atom z) ≤
      (∑ s, sliceWeight μ y b s) * moment (sliceWeight μ y b) (fun s => atom x s * atom z s) := by
  have h₀ : 0 ≤ sliceWeight μ y b := by
    intro s
    change 0 ≤ sliceWeight μ y b s
    unfold sliceWeight
    split <;> first | exact hp _ | exact le_rfl
  apply fkg_spin h₀
  intro s t
  by_cases hs : s y = b
  · by_cases ht : t y = b
    · simpa [sliceWeight,Pi.inf_apply,Pi.sup_apply,hs,ht] using hl s t
    rw [show sliceWeight μ y b t = 0 by simp [sliceWeight,ht],mul_zero]
    exact mul_nonneg (h₀ _) (h₀ _)
  rw [show sliceWeight μ y b s = 0 by simp [sliceWeight,hs],zero_mul]
  exact mul_nonneg (h₀ _) (h₀ _)

theorem plus (μ : Spin V → ℝ) (y : V) (f : Spin V → ℝ) :
    moment μ f = moment (sliceWeight μ y true) f + moment (sliceWeight μ y false) f := by
  rw [moment,moment,moment,←sum_add_distrib]
  apply sum_congr rfl
  intro s _
  cases h : s y <;> simp [sliceWeight,h]

theorem minus (μ : Spin V → ℝ) (y : V) (f : Spin V → ℝ) :
    moment μ (fun s => f s * atom y s) =
      moment (sliceWeight μ y true) f - moment (sliceWeight μ y false) f := by
  rw [moment,moment,moment,←sum_sub_distrib]
  apply sum_congr rfl
  intro s _
  cases h : s y <;> simp [sliceWeight,h,atom,spin]

variable [Fintype E] (G : Graph V E)
theorem cov_symm (x y : V) : G.covariance x y = G.covariance y x := by
  rw [←bil_atom,←bil_atom,bil_symm]

theorem cov_nonneg (hk : ∀ e, 0 ≤ G.K e) (x z : V) : 0 ≤ G.covariance x z := by
  rw [←bil_atom]
  exact div_nonneg (sub_nonneg.mpr (fkg_spin (fun s => (G.weight_pos s).le)
    (lattice G hk) x z)) (sq_nonneg _)

theorem conditional (hk : ∀ e, 0 ≤ G.K e) (x y z : V) :
    G.covariance x y * G.covariance y z ≤
      G.covariance x z * (1 - G.mean y ^ 2) := by
  have h₀ : 0 ≤ G.weight := fun s => (G.weight_pos s).le
  have hm (b) : 0 ≤ ∑ s, sliceWeight G.weight y b s := by
    apply sum_nonneg
    intro s _
    unfold sliceWeight
    split <;> first | exact h₀ _ | exact le_rfl
  have h₁ := mul_le_mul_of_nonneg_left (pinned_spin h₀ (lattice G hk) x y z true) (hm false)
  have h₂ := mul_le_mul_of_nonneg_left (pinned_spin h₀ (lattice G hk) x y z false) (hm true)
  have hz : G.Z = (∑ s, sliceWeight G.weight y true s) +
      (∑ s, sliceWeight G.weight y false s) := by
    simpa only [moment,mul_one,Graph.Z] using plus G.weight y (fun _ => 1)
  have hy : moment G.weight (atom y) = (∑ s, sliceWeight G.weight y true s) -
      (∑ s, sliceWeight G.weight y false s) := by
    simpa only [moment,mul_one,one_mul] using minus G.weight y (fun _ => 1)
  have he (u v) : G.covariance u v =
      moment G.weight (fun s => atom u s * atom v s) / G.Z -
        moment G.weight (atom u) / G.Z * (moment G.weight (atom v) / G.Z) := rfl
  rw [cov_symm G y z,he,he,he,show G.mean y = moment G.weight (atom y)/G.Z from rfl,
    minus,minus,hy,plus G.weight y (atom x),plus G.weight y (atom z),
    plus G.weight y (fun s => atom x s * atom z s)]
  have hp := G.Z_pos
  field_simp
  have h := mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) hp.le
  rw [hz] at h ⊢
  linarith only [h]

theorem supermul (hk : ∀ e, 0 ≤ G.K e) (x y z : V) :
    G.covariance x y * G.covariance y z ≤ G.covariance x z := by
  apply (conditional G hk x y z).trans
  exact mul_le_of_le_one_right (cov_nonneg G hk x z) (sub_le_self _ (sq_nonneg _))

end ConeMass
#print axioms ConeMass.conditional
#print axioms ConeMass.supermul
