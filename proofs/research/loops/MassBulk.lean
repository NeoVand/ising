import MassPath
open Finset Filter Topology
noncomputable section
namespace Spin

/-! # Infinite-volume plus-boundary correlations

The volume variable is a finite subset of the ambient lattice. Directed
convergence therefore applies to every exhaustion by centered cubes. -/

variable {T : Type} [DecidableEq T] {p u z : ℝ}

theorem mean_one (G : Net T) (hu : 0 ≤ u) (hz : 0 < z) (s : Finset T) :
    mean s (gas G u z) 1 = 1 := by
  simp [mean,raw,(gas_sum_pos G hu hz s).ne']

theorem mean_le (G : Net T) (hu : 0 ≤ u) (hz : 0 < z) (s : Finset T)
    {f : Fn T} {c : ℝ} (h : ∀ A, f A ≤ c) : mean s (gas G u z) f ≤ c := by
  rw [mean,div_le_iff₀ (gas_sum_pos G hu hz s),mul_comm c, sum_mul]
  exact sum_le_sum fun A _ => mul_le_mul_of_nonneg_left (h A) (gas_pos G hu hz _).le

theorem le_mean (G : Net T) (hu : 0 ≤ u) (hz : 0 < z) (s : Finset T)
    {f : Fn T} {c : ℝ} (h : ∀ A, c ≤ f A) : c ≤ mean s (gas G u z) f := by
  rw [mean,le_div_iff₀ (gas_sum_pos G hu hz s),mul_comm c, sum_mul]
  exact sum_le_sum fun A _ => mul_le_mul_of_nonneg_left (h A) (gas_pos G hu hz _).le

def bulkHit (G : Net T) (u z : ℝ) (A : Finset T) :=
  ⨆ s, mean s (gas G u z) (hit A)

def bulkCov (G : Net T) (u z : ℝ) (i j : T) :=
  bulkHit G u z {i,j} - bulkHit G u z {i} * bulkHit G u z {j}

def bulkRho (G : Net T) (u z : ℝ) (i j : T) :=
  bulkCov G u z i j / bulkCov G u z i i

theorem mono_hit (A : Finset T) : Monotone (hit A) := by
  intro B C h
  by_cases h1 : A ⊆ B
  · simp [hit,h1,h1.trans h]
  · simp [hit,h1]; split <;> norm_num

theorem bulk_hit_limit (G : Net T) (hu : 0 ≤ u) (hz : 0 < z) (A : Finset T) :
    Tendsto (fun s => mean s (gas G u z) (hit A)) atTop (𝓝 (bulkHit G u z A)) := by
  apply tendsto_atTop_ciSup
  · intro s t hst
    have h0 : (0 : Fn T) ≤ hit A := by
      intro B; change 0 ≤ hit A B; unfold hit; split <;> norm_num
    have hh := box_fkg G hu hz hst (g := 1) (mono_hit A) (fun _ _ _ => le_rfl)
      h0 (by intro B; exact zero_le_one)
    change _ * mean t (gas G u z) 1 ≤ mean t (gas G u z) (hit A * 1) at hh
    simpa only [mean_one G hu hz,mul_one] using hh
  · refine ⟨1,?_⟩
    rintro _ ⟨s,rfl⟩
    exact mean_le G hu hz s (fun B => by unfold hit; split <;> norm_num)

theorem bulk_cov_limit (G : Net T) (hu : 0 ≤ u) (hz : 0 < z) (i j : T) :
    Tendsto (fun s => cov s (gas G u z) (single i) (single j)) atTop
      (𝓝 (bulkCov G u z i j)) := by
  have hh : single i * single j = hit ({i,j} : Finset T) := by
    funext B
    simpa [single] using (hit_pair ({i} : Finset T) {j} B).symm
  simp only [cov,hh]
  exact (bulk_hit_limit G hu hz _).sub
    ((bulk_hit_limit G hu hz _).mul (bulk_hit_limit G hu hz _))

theorem bulk_cov_pos (G : Net T) (hu : 0 ≤ u) (hz : 0 < z) (i : T) :
    0 < bulkCov G u z i i := by
  have hi : ∀ᶠ s : Finset T in atTop, mean s (gas G u z) (single i) =
      mean s (gas G u z) (heat G u z i) := by
    filter_upwards [eventually_ge_atTop ({i} : Finset T)] with s hs
    unfold mean
    have h := heat_identity G hu hz (singleton_subset_iff.mp hs) (1 : Fn T) (fun _ _ => rfl)
    simp only [one_mul] at h
    rw [h]
  have ht := (bulk_hit_limit G hu hz {i}).congr' hi
  have hp : z/(1+z) ≤ bulkHit G u z {i} := by
    apply ge_of_tendsto ht
    filter_upwards with s
    apply le_mean G hu hz s
    intro A
    have h := odds_pos G hu hz i A
    unfold heat
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith [show z ≤ odds G u z i A from
      le_mul_of_one_le_right hz.le (one_le_pow₀ (by linarith : 1 ≤ 1+u))]
  have hr : 0 ≤ radius u := zero_le_one.trans (radius_one hu)
  have hq : bulkHit G u z {i} ≤ z*radius u/(1+z*radius u) := by
    apply le_of_tendsto ht
    filter_upwards with s
    apply mean_le G hu hz s
    intro A
    have h := odds_pos G hu hz i A
    unfold heat
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith [odds_cap G hu hz i A]
  have h1 : 0 < bulkHit G u z {i} := lt_of_lt_of_le (by positivity) hp
  have h2 : bulkHit G u z {i} < 1 := hq.trans_lt
    (by rw [div_lt_iff₀ (by positivity)]; linarith)
  simp only [bulkCov,insert_eq_of_mem (mem_singleton_self i)]
  nlinarith

theorem bulk_cov_step (G : Net T) (hr : Regime p u z) {i j o : T}
    (hj : j ∈ G.adj i) (ho : o ≠ i) :
    lead p u z / 2 * bulkCov G u z o j ≤ bulkCov G u z o i := by
  have h := bulk_cov_limit G hr.interaction.le hr.occupied o
  apply le_of_tendsto_of_tendsto ((h j).const_mul _) (h i)
  filter_upwards [eventually_ge_atTop ({i} : Finset T)] with s hs
  exact cov_step G hr (singleton_subset_iff.mp hs) hj ho

theorem bulk_path (G : Net T) (hr : Regime p u z)
    (a : ℕ → T) (he : ∀ k, a k ∈ G.adj (a (k+1))) (hn : ∀ k, a 0 ≠ a (k+1))
    (k : ℕ) : (lead p u z / 2)^k ≤ bulkRho G u z (a 0) (a k) := by
  have hq : 0 < lead p u z := lt_of_le_of_lt (by unfold err; positivity) hr.strict
  rw [bulkRho,le_div_iff₀ (bulk_cov_pos G hr.interaction.le hr.occupied _)]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ',mul_assoc]
    exact (mul_le_mul_of_nonneg_left ih (by positivity)).trans (bulk_cov_step G hr (he k) (hn k))

end Spin

#print axioms Spin.mean_one
#print axioms Spin.mean_le
#print axioms Spin.le_mean
#print axioms Spin.mono_hit
#print axioms Spin.bulk_hit_limit
#print axioms Spin.bulk_cov_limit
#print axioms Spin.bulk_cov_pos
#print axioms Spin.bulk_cov_step
#print axioms Spin.bulk_path
