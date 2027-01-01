import ColorGap
import ColorBulk

/-! The uniform Lee–Yang bound retains the factor 1/j. A crude real-field
bound, of either sign, kills all orders below n. We only need it at large
field. The constant in that comparison disappears from the conclusion. -/
noncomputable section
open IsingCover IsingCover.Periodic IsingWind IsingWind.Flat TilePressure
open Real Finset Filter Topology
open scoped Classical

namespace ColorTail

theorem sharp_bound {a : ℕ → ℝ} {z C : ℝ} {n : ℕ} (hn : 0 < n)
    (ha : ∀ j, |a j| ≤ 2 / (j:ℝ))
    (h : ∀ᶠ x : ℝ in 𝓝[>] (0:ℝ), |∑' j, a j * x^j| ≤ C * x^n)
    (hz : 0 < z) (hz' : z < 1) : |∑' j, a j * z^j| ≤ 2*z^n/(n*(1-z)) := by
  have hu (j : ℕ) : |a j| ≤ 2 := by
    rcases Nat.eq_zero_or_pos j with rfl|hj
    · exact (ha 0).trans (by norm_num)
    exact (ha j).trans (div_le_self (by norm_num) (by exact_mod_cast hj))
  have hh : ∑ j ∈ range n, a j * z^j = 0 :=
    sum_eq_zero fun j hj => by rw [vanish hu h j (mem_range.mp hj),zero_mul]
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hd (j : ℕ) : |(n:ℝ) * a (j+n)| ≤ 2 := by
    rw [abs_mul,abs_of_pos hn',mul_comm]
    apply (le_div_iff₀ hn').mp
    exact (ha _).trans (div_le_div_of_nonneg_left (by norm_num) hn'
      (by exact_mod_cast Nat.le_add_left n j))
  have he := geometric (a:=fun i => n * a (i+n)) hd hz hz'
  simp_rw [mul_assoc,tsum_mul_left,abs_mul,abs_of_pos hn'] at he
  rw [← (summable hu hz hz').sum_add_tsum_nat_add n,hh,zero_add]
  simp_rw [pow_add,← mul_assoc,tsum_mul_right]
  rw [abs_mul,abs_of_pos (pow_pos hz _)]
  have he' : |∑' j, a (j+n)*z^j| ≤ (2/(1-z))/n :=
    (le_div_iff₀ hn').mpr (by rw [mul_comm]; exact he)
  refine (mul_le_mul_of_nonneg_right he' (pow_pos hz n).le).trans_eq ?_
  rw [div_eq_mul_inv,div_eq_mul_inv,div_eq_mul_inv,mul_inv]
  ring

end ColorTail

namespace FieldColor

def sharpSeries (K : ℝ) (p : ℝ → ℝ) : Prop :=
  ∃ a : ℕ → ℝ, (∀ j, |a j| ≤ 1 / (j:ℝ)) ∧
    ∀ h : ℝ, 0 < h → p h = K+h - ∑' j, a j * exp (-2*h)^j

theorem sharp_lattice (Γ : AddSubgroup Cubic) [Fintype (Cubic ⧸ Γ)]
    [DecidableEq (Cubic ⧸ Γ)] {k : ℝ} (hk : 0 ≤ k) :
    sharpSeries (3*k) (fun h => pressure Γ axis (fun _ => k) h) := by
  let G := Periodic.lattice Γ axis (fun _ => k) 0
  let N : ℝ := Fintype.card (Cubic ⧸ Γ)
  have hn : N ≠ 0 := by unfold N; positivity
  have hK : (∑ e, G.K e) = N * 3 * k := by
    simp [G,Periodic.lattice,N,Fintype.card_prod]
  obtain ⟨a,_,ha,hs⟩ := G.lee_sharp (fun _ => hk)
  refine ⟨a,ha,?_⟩
  intro h hh
  change Real.log (G.withField h).Z / N = _
  rw [hs h hh,hK,div_eq_iff hn]
  unfold N
  ring

theorem sharp_difference {K C : ℝ} {p r : ℝ → ℝ} {n : ℕ} (hn : 0 < n)
    (hp : sharpSeries K p) (hr : sharpSeries K r)
    (hd : ∀ h : ℝ, 0 < h → |p h-r h| ≤ C * cost h n)
    {h : ℝ} (hh : 0 < h) :
    |p h-r h| ≤ 2*exp (-2*h)^n / (n*(1-exp (-2*h))) := by
  obtain ⟨a,ha,ea⟩ := hp
  obtain ⟨b,hb,eb⟩ := hr
  have small {f : ℕ → ℝ} (hf : ∀ j, |f j| ≤ 1 / (j:ℝ)) (j : ℕ) :
      |f j| ≤ 2 := by
    rcases Nat.eq_zero_or_pos j with rfl|hj
    · exact (hf 0).trans (by norm_num)
    exact (hf j).trans ((div_le_self zero_le_one (by exact_mod_cast hj)).trans (by norm_num))
  have hs (j : ℕ) : |b j-a j| ≤ 2 / (j:ℝ) :=
    (abs_sub _ _).trans ((add_le_add (hb j) (ha j)).trans_eq (by ring))
  have eq (u : ℝ) (hu : 0 < u) : p u - r u = ∑' j, (b j-a j)*exp (-2*u)^j := by
    have hx := exp_lt_one_iff.mpr (show -2*u < 0 by linarith)
    have sa := ColorTail.summable (small ha) (exp_pos _) hx
    have sb := ColorTail.summable (small hb) (exp_pos _) hx
    simp_rw [sub_mul]
    rw [ea u hu,eb u hu,sb.tsum_sub sa]
    ring
  rw [eq h hh]
  apply ColorTail.sharp_bound (C:=|C| *(4*2^n)) hn hs _ (exp_pos _)
    (exp_lt_one_iff.mpr (by linarith))
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0:ℝ) < 1/8)] with x hx
  let u := -log x/2
  have hu : 0 < u := by unfold u; linarith [log_neg hx.1 (show x < 1 by linarith [hx.2])]
  have he : exp (-2*u) = x := by rw [show -2*u = log x by unfold u; ring,exp_log hx.1]
  have he' := eq u hu
  rw [he] at he'
  rw [←he',mul_assoc |C|]
  exact (hd u hu).trans (mul_le_mul (le_abs_self _) (cost_small hn hu he.symm hx.2.le)
    (cost_nonneg hn hu) (abs_nonneg _))

end FieldColor
#print axioms ColorTail.sharp_bound
#print axioms FieldColor.sharp_lattice
#print axioms FieldColor.sharp_difference
