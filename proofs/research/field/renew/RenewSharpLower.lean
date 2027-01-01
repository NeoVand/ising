import RenewSharp
import ZeroRate

/-! Converse to the sharp finite test. At every radius the shell sum
is bounded below by the exponential evaluated at the true axial mass.
This gives a computable enclosure from a single finite cube. -/
noncomputable section
namespace FieldParity.Local.Zero
open Finset IsingCover Real Filter Topology IsingWind.Flat TilePressure
open scoped Classical
variable {κ h b : ℝ}
variable {r : ℕ}

theorem sharp_far (hk : 0 < κ) (hb : 0 ≤ b) (hf : fast κ b r)
    {x : Cubic} {j : ℕ} (hx : x ∉ cube j) :
    C 0 (cubicK κ) x 0 ≤ exp (b * ((r:ℝ)+1-j)) := by
  rw [C,singleton_vanishes hk.le,zero_mul,sub_zero]
  apply le_of_tendsto (limit 0 (cubicK κ) le_rfl (cubic_pos hk.le) (pair x 0))
  filter_upwards [eventually_ge_atTop ({x,0} : Finset Cubic)] with Λ hL
  have ha : x ∈ Λ := hL (by simp)
  have hz : (0:Cubic) ∈ Λ := hL (by simp)
  let y : Λ := ⟨x,ha⟩
  let z : Λ := ⟨0,hz⟩
  have he : y ∉ (free κ Λ).balls j z := by
    intro hy
    obtain ⟨v,hv,h⟩ := (free κ Λ).inside.mp hy
    change x = 0 + v at h
    rw [zero_add] at h
    exact hx (h.symm ▸ hv)
  rw [show momentAt 0 (cubicK κ) (pair x 0) Λ = _ from Suscept.pair_read hz y]
  exact remote hk.le (fun _ => rfl) (fun _ => cubic_pos hk.le _ _) (free κ Λ).growth
    ((free κ Λ).decode (free_clear Λ _)) hb hf j z y he

theorem fast_le_axial (hk : 0 < κ) (hb : 0 ≤ b) (hf : fast κ b r) :
    b ≤ lengthRate hk (le_refl 0) (axis 0) := by
  let L := b * ((r:ℝ)+2)
  have h0 : Tendsto (fun n : ℕ => L / (n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have ht : Tendsto (fun n : ℕ => b - L / (n:ℝ)) atTop (𝓝 b) := by
    simpa using h0.const_sub b
  apply le_of_tendsto_of_tendsto ht (inverse_length hk le_rfl (axis 0))
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  have hx : n • axis 0 ∉ cube (n-1) := by
    intro h
    have hu : (n • axis 0) 0 ≤ ((n-1:ℕ):ℤ) := (mem_Icc.mp h).2 0
    simp [axis] at hu
    omega
  have hc : 0 < C 0 (cubicK κ) (n • axis 0) 0 := (physicalCorrelation hk le_rfl).pos _
  have he := log_le_log hc (sharp_far hk hb hf hx)
  rw [log_exp,Nat.cast_sub (show 1 ≤ n from hn),Nat.cast_one] at he
  have hpos : (0:ℝ) < n := by exact_mod_cast hn
  rw [le_div_iff₀ hpos,sub_mul,div_mul_cancel₀ _ hpos.ne']
  unfold L
  linarith only [he]

theorem sharp_lower (hk : 0 < κ) (r : ℕ) :
    exp (-lengthRate hk (le_refl 0) (axis 0) * ((r:ℝ)+1)) ≤
      ∑ z ∈ shell r, test κ r z := by
  let m := lengthRate hk (le_refl 0) (axis 0)
  have hm : 0 ≤ m := by
    have h := length_lower hk (le_refl 0) (axis 0)
    simpa [m] using h
  by_contra! hu
  have ht : Continuous (fun d : ℝ => exp (-d * ((r:ℝ)+1))) := by fun_prop
  have h : ∀ᶠ d in 𝓝[>] m, (∑ z ∈ shell r, test κ r z) < exp (-d * ((r:ℝ)+1)) :=
    ht.continuousAt.continuousWithinAt.tendsto.eventually (lt_mem_nhds hu)
  have h' : ∀ᶠ d in 𝓝[>] m, m < d := self_mem_nhdsWithin
  obtain ⟨d,hd,hf⟩ := (h'.and h).exists
  exact hd.not_ge (fast_le_axial hk (hm.trans hd.le) (r:=r) hf.le)

end FieldParity.Local.Zero
#print axioms FieldParity.Local.Zero.fast_le_axial
#print axioms FieldParity.Local.Zero.sharp_lower
