import ChainSeam

/-!
Thermodynamic limit of the nearest-neighbor Ising pressure. Any finite-index
shape gives the same pressure. No restrictions on the interaction or field.
-/
open IsingWind IsingWind.Flat Filter
open scoped Classical Topology
noncomputable section
namespace TilePressure

variable (k h : ℝ)
def box (n : ℕ) : ℝ :=
  if hn : n = 0 then 0 else
    letI : NeZero n := ⟨hn⟩
    (model (jump n) k h).pressure

theorem close (Δ : AddSubgroup Cubic) {n m : ℕ} [Fintype (Cubic ⧸ family Δ m)]
    [DecidableEq (Cubic ⧸ family Δ m)] (hn : 0 < n) (hm : 0 < m) (hd : n ∣ m) :
    |pressure (family Δ m) axis (fun _ => k) h - box k h n| ≤ 6*|k|/(n:ℝ) := by
  let : NeZero n := ⟨hn.ne'⟩
  simp only [box,hn.ne',↓reduceDIte]
  apply seam_bound
  rw [reduce_kernel]
  intro x hx
  obtain ⟨v,_,rfl⟩ := mem_family.mp hx
  rw [size_eq hm]
  obtain ⟨l,rfl⟩ := hd
  exact AddMonoidHom.mem_range.mpr ⟨l • v,by rw [mul_smul];rfl⟩

theorem pair {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    dist (box k h m) (box k h n) ≤ 6*|k|/(m:ℝ) + 6*|k|/(n:ℝ) := by
  let Δ : AddSubgroup Cubic := ⊤
  let : Fintype (Cubic ⧸ family Δ (m*n)) := vertices ⊤ _
  have hm' := close k h Δ hm (mul_pos hm hn) (dvd_mul_right _ _)
  have hn' := close k h Δ hn (mul_pos hm hn) (dvd_mul_left _ _)
  rw [abs_sub_comm] at hm'
  rw [Real.dist_eq]
  exact (abs_sub_le _ _ _).trans (add_le_add hm' hn')

theorem box_cauchy : CauchySeq (box k h) := by
  rw [Metric.cauchySeq_iff]
  intro ε hε
  have he := (tendsto_const_div_atTop_nhds_zero_nat (6*|k|)).eventually (gt_mem_nhds (half_pos hε))
  obtain ⟨N,hN⟩ := eventually_atTop.mp (he.and (eventually_gt_atTop (0:ℕ)))
  refine ⟨N,?_⟩
  intro m hm n hn
  apply (pair k h (hN m hm).2 (hN n hn).2).trans_lt
  exact (add_lt_add (hN m hm).1 (hN n hn).1).trans_eq (add_halves ε)

theorem all_shapes {P : ℝ} (hb : Tendsto (box k h) atTop (𝓝 P))
    (Δ : AddSubgroup Cubic) [∀ n, Fintype (Cubic ⧸ family Δ n)]
    [∀ n, DecidableEq (Cubic ⧸ family Δ n)] :
    Tendsto (fun n => pressure (family Δ n) axis (fun _ => k) h) atTop (𝓝 P) := by
  rw [Metric.tendsto_nhds] at hb ⊢
  intro ε hε
  have he := (tendsto_const_div_atTop_nhds_zero_nat (6*|k|)).eventually (gt_mem_nhds (half_pos hε))
  filter_upwards [eventually_gt_atTop (0:ℕ),he,hb _ (half_pos hε)] with n hn hd hv
  apply (dist_triangle _ (box k h n) _).trans_lt
  rw [Real.dist_eq]
  exact (add_lt_add ((close k h Δ hn hn (dvd_refl n)).trans_lt hd) hv).trans_eq (add_halves ε)

theorem bulk_pressure :
    ∃ P : ℝ, ∀ (Δ : AddSubgroup Cubic) [Δ.FiniteIndex]
      [∀ n, Fintype (Cubic ⧸ family Δ n)] [∀ n, DecidableEq (Cubic ⧸ family Δ n)],
      Tendsto (fun n => pressure (family Δ n) axis (fun _ => k) h) atTop (𝓝 P) := by
  obtain ⟨P,hP⟩ := cauchySeq_tendsto_of_complete (box_cauchy k h)
  exact ⟨P,fun Δ _ _ _ => all_shapes k h hP Δ⟩

end TilePressure
#print axioms TilePressure.close
#print axioms TilePressure.pair
#print axioms TilePressure.box_cauchy
#print axioms TilePressure.all_shapes
#print axioms TilePressure.bulk_pressure
