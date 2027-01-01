import SlabKernel
import SlabActive
import SlabDelete

/-! Slab estimates for the physical cubic lattice. -/
noncomputable section
namespace FieldParity.Local.Slabs
open IsingCover Finset Real Filter Topology IsingWind.Flat TilePressure
open scoped Classical
variable {κ h : ℝ}

variable {V E : Type} [DecidableEq V] [Fintype E]
  {G : Graph V E} {A B : Finset V} {s : ℤ} {p : V → ℤ}

def gap (G : Graph V E) (p : V → ℤ) (A B : Finset V) (e f : E) :=
  (p (pick G B e) - p (pick G A f) - 2).toNat

theorem gap_valid (hp : Height G p) {e f : E} (he : e ∈ removed G B)
    (hf : f ∈ removed G A) :
    Apart G (foot G e) (foot G f) (gap G p A B e f) := by
  by_cases hz : gap G p A B e f = 0
  · rw [hz]
    exact apart_zero G _ _
  intro x hx y hy
  have h₁ := neighbors p hp he hy
  have h₂ := neighbors p hp hf hx
  refine ⟨p,hp,?_⟩
  unfold gap at hz ⊢
  omega

theorem shared_edge [DecidableEq E] (hp : Height G p)
    (ha : ∀ v ∈ A, p v ≤ s) (hb : ∀ v ∈ B, s < p v)
    {e : E} (he : e ∈ removed G A ∩ removed G B) :
    p (pick G A e) = s := by
  obtain ⟨h₁,h₂⟩ := mem_inter.mp he
  have h₃ := ha _ (picked h₁)
  have h₄ := hb _ (picked h₂)
  have hv := hp e (mem_filter.mp h₁).2.1
  unfold pick at *
  split_ifs at * <;> omega

def chargeAt (G : Graph V E) (p : V → ℤ) (A : Finset V) (h : ℝ) (s : ℤ) :=
  ∑ e ∈ removed G A, K h s (p (pick G A e))

theorem double (h : ℝ) (G : Graph V E) (ha : ∀ v ∈ A, p v ≤ s)
    (hb : ∀ v ∈ B, s < p v) :
    (∑ e ∈ removed G B, ∑ f ∈ removed G A, cost h (gap G p A B e f)) ≤
      (4 * exp (α h)) * chargeAt G p B h s * chargeAt G p A h s := by
  unfold chargeAt
  rw [mul_sum _ _ (4 * exp (α h)),sum_mul]
  apply sum_le_sum
  intro e he
  rw [mul_sum]
  exact sum_le_sum fun f hf => kernel_cost h (ha _ (picked hf)) (hb _ (picked he))

def loss (κ h D : ℝ) := κ*D + (4 * exp (α h)) * D * D

variable [Fintype V] [DecidableEq E]

theorem seam (G : Graph V E) (hk : ∀ e, 0 ≤ G.K e) (hk' : ∀ e, G.K e ≤ κ)
    (hk₀ : 0 ≤ κ) (hh : 0 ≤ h) (hh' : ∀ v, h ≤ G.h v)
    (hp : Height G p) (ha : ∀ v ∈ A, p v ≤ s) (hb : ∀ v ∈ B, s < p v)
    {L : ℝ} (hla : chargeAt G p A h s ≤ L) (hlb : chargeAt G p B h s ≤ L) :
    ConeMass.tau G (A ∪ B) ≤ ConeMass.tau G A * ConeMass.tau G B * exp (loss κ h L) := by
  have hd : Disjoint A B := disjoint_left.mpr fun v hv hw => (hb v hw).not_ge (ha _ hv)
  apply (delete_two G hk hh hh' A B hd _ (fun _ he _ hf => gap_valid hp he hf)).trans
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (ConeMass.tau_nonneg _ _) (ConeMass.tau_nonneg _ _))
  apply exp_le_exp.mpr
  have hn (D) : 0 ≤ chargeAt G p D h s := sum_nonneg fun _ _ => (Kpos ..).le
  have hl := (hn A).trans hla
  unfold loss
  apply add_le_add
  · apply le_trans _ (mul_le_mul_of_nonneg_left hla hk₀)
    unfold chargeAt
    rw [mul_sum]
    apply le_trans (b:=∑ e ∈ removed G A ∩ removed G B, κ * K h s (p (pick G A e)))
    · apply sum_le_sum
      intro e he
      simpa [shared_edge hp ha hb he,K,ConeMass.kernel] using hk' e
    exact sum_le_sum_of_subset_of_nonneg inter_subset_left
      (fun _ _ _ => mul_nonneg hk₀ (Kpos ..).le)
  apply (double h G ha hb).trans
  exact mul_le_mul (mul_le_mul_of_nonneg_left hlb (by positivity)) hla (hn A) (by positivity)

end FieldParity.Local.Slabs
#print axioms FieldParity.Local.Slabs.gap_valid
#print axioms FieldParity.Local.Slabs.seam
