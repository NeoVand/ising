import PinCompare
open IsingCover Finset Filter Topology
noncomputable section
namespace HardPin
variable {V L D T : Type*} [MetricSpace T] [Fintype V] [Fintype L] [DecidableEq V]
  [Fintype D] {G : Graph V L} {z : V → T} {δ : ℝ}

theorem Contract.bulk_bound (C : Contract G z δ D) {u a : ℝ} (hu : 0 ≤ u) (ha : 0 < a)
    {r : V → Spin.Site} (hr : Function.Injective r)
    {I : ℕ → V → Prop}
    (hs : ∀ k i, I (k+1) i → ∀ d, I k (C.neigh i d))
    (hm : ∀ k i, I (k+1) i → ∀ A, C.prob i (readGas r A) = Spin.heat Spin.cubic u a (r i) A)
    (k : ℕ) {i j : V} (hi : I k i) (hj : I k j) :
    |G.covariance i j / 2 - 2 * Spin.bulkCov Spin.cubic u a (r i) (r j)| ≤ 16*(1/2:ℝ)^k := by
  have ht := ((Spin.bulk_cov_limit Spin.cubic hu ha (r i) (r j)).const_mul 2).const_sub
    (G.covariance i j / 2)
  apply le_of_tendsto ht.abs
  filter_upwards [eventually_ge_atTop (univ.image r)] with s hset
  let ε := (1/2:ℝ)^k / 2
  have he : 0 < ε := by unfold ε; positivity
  have hg : Prob (view r u a s) := view_prob hu ha
  obtain ⟨J,h,opt⟩ := near (full G) hg he
  have hc (n : ℕ) (v : V) (hv : I (n+1) v) :
      J (gap v) ≤ J (fun t => |C.prob v t.1 - C.prob v t.2|) + ε := by
    have st : Stationary v (C.prob v) (law G 1) := stationary (C.odds v) (fun _ => rfl)
    exact opt v _ st (view_stationary hr hu ha v (hset (mem_image_of_mem r (mem_univ v)))
      _ st.lb st.ub (hm n v hv))
  change |G.covariance i j / 2 - 2 * Spin.cov s _ _ _| ≤ _
  rw [graph_cov, ← view_cov r u a s i j, ← mul_sub,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  have ha' := C.backward h he.le hs hc k i hi
  have hb' := C.backward h he.le hs hc k j hj
  unfold ε at ha' hb'
  linarith [h.delta (full G) hg i j]

end HardPin
#print axioms HardPin.Contract.backward
#print axioms HardPin.Contract.bulk_bound

