import LocalFourier
import SpinSynthesis
noncomputable section
namespace FieldParity.Local
open IsingCover Finset Real Filter Topology IsingWind.Flat TilePressure
open WindingBand SpinOverlap
open scoped Classical
open IsingBand IsingCyclic SpinSynthesis

variable {p : Pole.Law}

theorem layer_sum (H : HasSum (Pole.massAt p) 1) :
    HasSum (fun t => aug (p t)) 1 := by
  have hs := H.summable
  have he : (fun t => aug (p t)) = fun t => ∑' u, Pole.massAt p (t,u) := by
    funext t
    rw [aug_eq,tsum_eq_sum (s:=(p t).coeff.support)]
    · rfl
    · exact fun u hu => Finsupp.notMem_support_iff.mp hu
  rw [he]
  exact hs.prod.hasSum_iff.mpr (hs.tsum_prod.symm.trans H.tsum_eq)

/-- No normalized block law of positive heights admits a uniform exponential
upper bound for all of its convolution powers at once. -/
theorem no_extra_gap (hp : Pole.Positive p) (H : HasSum (Pole.massAt p) 1)
    {D δ : ℝ} (hD : 0 ≤ D) (hd : 0 < δ)
    (hu : ∀ b t : ℕ, 0 < b → b ≤ t → aug (Pole.blocks p b t) ≤ D * rate δ t) :
    False := by
  have he : exp (-δ) < 1 := exp_lt_one_iff.mpr (by linarith)
  obtain ⟨N,hN⟩ := ((layer_sum H).tendsto_sum_nat.eventually (lt_mem_nhds he)).exists
  let s := ∑ t ∈ range (N+1), aug (p t)
  have hm : exp (-δ) < s := by
    unfold s
    rw [sum_range_succ]
    refine lt_add_of_lt_of_nonneg hN ?_
    rw [aug_eq]
    exact sum_nonneg (fun _ _ => hp.nonneg _ _)
  have hy : s / exp (-δ) ≤ 1 := by
    apply no_growth (C:=((N:ℝ)+1)*D)
    intro b hb
    rw [div_pow,div_le_iff₀ (by positivity)]
    have hb' : 0 < b := by exact_mod_cast (show (0:ℝ) < b by linarith)
    have hq : rate δ b = exp (-δ)^b := by rw [rate,mul_comm,exp_nat_mul]
    have hh : ∀ t ∈ range (N*b+1), aug (Pole.blocks p b t) ≤ D * rate δ b := by
      intro t _
      rcases lt_or_ge t b with h|h
      · rw [high_block hp _ _ h,map_zero]
        exact mul_nonneg hD (rate_pos _ _).le
      · refine (hu _ _ hb' h).trans (mul_le_mul_of_nonneg_left ?_ hD)
        exact exp_le_exp.mpr (mul_le_mul_of_nonpos_left (Nat.cast_le.mpr h) (by linarith))
    apply ((grow hp N b).trans (sum_le_sum hh)).trans
    rw [sum_const,card_range,nsmul_eq_mul,hq]
    push_cast
    have ht : (b:ℝ) ≤ b^3 := le_self_pow₀ hb (by decide)
    have ht' : (N:ℝ) * b + 1 ≤ (N+1:ℝ) * b^3 := by nlinarith [Nat.cast_nonneg (α:=ℝ) N]
    convert mul_le_mul_of_nonneg_right ht' (by positivity : 0 ≤ D * exp (-δ)^b) using 1
    ring
  exact (not_lt.mpr ((div_le_one (exp_pos _)).mp hy)) hm

/-- A finite open-word chart at each displacement, with its untilted mass
bounded by the physical spin correlation. -/
structure OpenChart (p : Pole.Law) (κ h m : ℝ) (t : ℕ) (u : Offset) where
  I : Type
  fi : Fintype I
  A : Type
  G : I → Batch t
  B : Book A p
  chart : Atlas G B u
  spin : (∑ i, openBatch (G i)) * rate m t ≤ corr κ h t u

attribute [instance] OpenChart.fi

def HasOpen (p : Pole.Law) (κ h m : ℝ) := ∀ t, 0 < t → ∀ u, Nonempty (OpenChart p κ h m t u)


variable {κ h m : ℝ}

theorem open_le (H : HasOpen p κ h m) (hp : Pole.Positive p)
    (hk : 0 ≤ κ) (hh : 0 < h)
    (b t : ℕ) (hb : 0 < b) (ht : b ≤ t) :
    aug (Pole.blocks p b t) * rate m t ≤ Bulk.fourier (corr κ h) t 0 := by
  have hd := physical_decay hk hh
  have hzero : Bulk.fourier (corr κ h) t 0 = ∑' u, corr κ h t u := by
    simp [Bulk.fourier,Bulk.term,Bulk.angle]
  have hs : Summable (corr κ h t) := by simpa [Bulk.term,Bulk.angle] using hd.hs t 0
  rw [hzero,aug_eq,sum_mul]
  apply le_trans _ (hs.sum_le_tsum (Pole.blocks p b t).coeff.support (fun u _ => (hd.bounds t u).1))
  apply sum_le_sum
  intro u _
  obtain ⟨w⟩ := H t (hb.trans_le ht) u
  apply le_trans _ w.spin
  apply mul_le_mul_of_nonneg_right _ (rate_pos _ _).le
  have hw := w.chart.rooted
  rw [show (∑ i, openBatch (w.G i)) = _ from hw]
  cases b with
  | zero => omega
  | succ b =>
    exact single_le_sum (f:=fun i => (Pole.blocks p (i+1) t).coeff u)
      (fun _ _ => hp.positive_block _ _ _) (mem_range.mpr (by omega))

/-- The spin residue cannot vanish. The only lower comparison needed is
for single finite open charts. No asymptotic lower rate for spins is used. -/
theorem visible {R D d g : ℝ} {ω A : Patch R → ℝ} (hr : 0 < R)
    (hκ : 0 ≤ κ) (hh : 0 < h) (hdg : d < g) (h0 : ω (center hr) = m)
    (hp : Pole.Positive p) (hs : HasSum (Pole.massAt p) 1)
    (H : HasOpen p κ h m) (ha : Amplitude D d g ω (spinF (corr κ h)) A) :
    0 < A (center hr) := by
  by_contra! hz
  have hzero := le_antisymm hz (ha.bounds _).1
  have hD := (ha.bounds (center hr)).1.trans (ha.bounds (center hr)).2.1
  apply no_extra_gap hp hs hD (sub_pos.mpr hdg)
  intro b t hb ht
  have hu := ha.error (center hr) t
  rw [hzero,sub_zero,SpinOverlap.tilt,h0] at hu
  exact le_of_mul_le_mul_right ((open_le H hp hκ hh b t hb ht).trans
    ((div_le_iff₀ (rate_pos m t)).mp ((le_abs_self _).trans hu))) (rate_pos _ _)

end FieldParity.Local
#print axioms FieldParity.Local.layer_sum
#print axioms FieldParity.Local.no_extra_gap
#print axioms FieldParity.Local.open_le
#print axioms FieldParity.Local.visible
