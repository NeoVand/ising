import WindOdd
import MassAxial

/-! From the plus-boundary cubic gas to the correlation data for periodic winding. -/
open IsingWind IsingWind.Flat Spin Finset Real Filter
open scoped Topology
noncomputable section
namespace BulkBridge

def atSite : Cubic →+ Site where
  toFun v := (v 0, v 1, v 2)
  map_zero' := rfl
  map_add' _ _ := rfl

def half (u z : ℝ) (x : Site) := 2 * bulkCov cubic u z 0 x

variable {p u z : ℝ}

theorem diag (hr : Regime p u z) : 0 < half u z 0 := by
  exact mul_pos (by norm_num) (bulk_cov_pos cubic hr.interaction.le hr.occupied 0)

theorem cap (hr : Regime p u z) (x : Site) : half u z x ≤ 1 := by
  have h := mul_le_mul_of_nonneg_left
    (bulk_cov_le_diag cubic hr.interaction.le hr.occupied 0 x) (by norm_num : (0:ℝ) ≤ 2)
  refine h.trans ?_
  simp only [bulkCov,Finset.insert_eq_of_mem (mem_singleton_self _)]
  nlinarith [sq_nonneg (2 * bulkHit cubic u z {0} - 1)]

theorem glue (hr : Regime p u z) (x y : Site) :
    half u z x * half u z y ≤ half u z (x+y) * half u z 0 := by
  have h := bulk_triangle cubic hr.interaction.le hr.occupied 0 x (x+y)
  have h₁ := cubic_cov_shift u z x 0 y
  have h₂ := cubic_cov_shift u z x 0 0
  rw [add_zero] at h₁ h₂
  rw [h₁,h₂] at h
  unfold half
  linarith

theorem symmetric (u z : ℝ) (x : Site) : half u z (-x) = half u z x := by
  have h := cubic_cov_shift u z x 0 (-x)
  simp only [add_zero,add_neg_cancel] at h
  unfold half
  rw [← h,bulkCov,bulkCov,Finset.pair_comm,mul_comm (bulkHit _ _ _ {x})]

def len (x : Site) := x.1.natAbs + x.2.1.natAbs + x.2.2.natAbs

theorem descent (x : Site) (hx : x ≠ 0) :
    ∃ y ∈ cubic.adj x, len y + 1 = len x := by
  have h : x.1 ≠ 0 ∨ x.2.1 ≠ 0 ∨ x.2.2 ≠ 0 := by
    simp [Prod.ext_iff] at hx
    omega
  change ∃ y ∈ steps3.map (Equiv.addLeft x).toEmbedding, _
  simp only [Finset.mem_map,steps3,mem_insert,mem_singleton]
  simp only [or_and_right,exists_or, exists_eq_left,Equiv.toEmbedding_apply]
  simp [len]
  omega

theorem sandwich (hr : Regime p u z) (x : Site) :
    (lead p u z/2)^len x * half u z 0 ≤ half u z x ∧
    half u z x ≤ (1/2:ℝ)^len x * half u z 0 := by
  constructor
  · induction x using (measure len).wf.induction with
    | h x ih =>
      by_cases hx : x = 0
      · simp [hx,len]
      obtain ⟨y,hy,he⟩ := descent x hx
      have hq : 0 < lead p u z := lt_of_le_of_lt (by unfold err; positivity) hr.strict
      have hb := bulk_cov_step cubic hr hy (Ne.symm hx)
      rw [← he,pow_succ',mul_assoc]
      refine (mul_le_mul_of_nonneg_left (ih y (show len y < len x by omega))
        (by positivity : 0 ≤ lead p u z/2)).trans ?_
      unfold half
      linarith
  · have h (i j : Site) (hj : j ∈ cubic.adj i) : len i ≤ len j + 1 := by
      obtain ⟨a,ha,rfl⟩ := mem_map.mp hj
      change len i ≤ len (i+a) + 1
      simp only [steps3,mem_insert,mem_singleton] at ha
      rcases ha with rfl|rfl|rfl|rfl|rfl|rfl <;> simp [len] <;> omega
    have hh := bulk_decay cubic hr 0 len rfl h (len x) x le_rfl
    unfold half
    linarith

theorem positive (hr : Regime p u z) (x : Site) : 0 < half u z x := by
  have hq : 0 < lead p u z := lt_of_le_of_lt (by unfold err; positivity) hr.strict
  exact lt_of_lt_of_le (mul_pos (pow_pos (half_pos hq) _) (diag hr)) (sandwich hr x).1

def physical (hr : Regime p u z) : Correlation Cubic where
  F v := half u z (atSite v)
  pos _ := positive hr _
  bound _ := cap hr _
  super v w := glue hr (atSite v) (atSite w)

end BulkBridge

#print axioms BulkBridge.diag
#print axioms BulkBridge.cap
#print axioms BulkBridge.glue
#print axioms BulkBridge.symmetric
#print axioms BulkBridge.descent
#print axioms BulkBridge.sandwich
#print axioms BulkBridge.positive
#print axioms BulkBridge.physical
