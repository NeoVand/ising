import SlabTorusCov

/-! Estimates on an arbitrary rectangular cubic torus with arbitrary seam displacement. -/
noncomputable section
namespace FieldParity.Local.Zero
open Finset IsingCover Real Filter Topology IsingWind.Flat TilePressure
open FieldGlue.Box FieldGlue.Close
open scoped Classical
variable {κ h : ℝ} {t a b R d : ℕ} [NeZero t] [NeZero a] [NeZero b]


variable {q : ℝ}

theorem torus_power (hk : 0 ≤ κ) (h₀ : 0 ≤ q)
    (w : Plane a b) (o : Pt t a b) (d : ℕ)
    (hu : ∀ z : Pt t a b,
      q ≤ (lattice t w κ h).covariance (torusMove w z (d • axis 0)) z)
    (k : ℕ) (hk' : 0 < k) :
    q^k ≤ (lattice t w κ h).covariance (torusMove w o ((d*k) • axis 0)) o := by
  induction k with
  | zero => exact (Nat.lt_irrefl _ hk').elim
  | succ k ih =>
    by_cases he : k = 0
    · subst k
      simpa using hu o
    let z := torusMove w o ((d*k) • axis 0)
    let G := lattice t w κ h
    rw [pow_succ',Nat.mul_succ,add_smul,←move_add]
    exact (mul_le_mul (hu z) (ih (Nat.pos_of_ne_zero he)) (pow_nonneg h₀ _) (h₀.trans (hu z))).trans
      (weak_product G (fun _ => hk) _ z _)

/-- Every strict lower trial for a bulk correlation persists at every point
of every sufficiently large rectangular torus, even with seam shift. -/
theorem persistent (hk : 0 ≤ κ) (hh : 0 < h) (x : Cubic) (hu : q < C h (cubicK κ) x 0) :
    ∃ L : ℕ, ∀ {t a b : ℕ} [NeZero t] [NeZero a] [NeZero b], L < t → L < a → L < b →
      ∀ (w : Plane a b) (o : Pt t a b),
        q ≤ (lattice t w κ h).covariance (torusMove w o x) o := by
  have he : 0 < (C h (cubicK κ) x 0 - q) / 3 := by linarith
  obtain ⟨m,hm,hl⟩ := ((field_small hh he).and (fit_depth {x,0})).exists
  refine ⟨2*(2*m+1),?_⟩
  intro t a b _ _ _ ht ha hb w o
  have hx := hl x (by simp)
  have hz := hl 0 (by simp)
  have hs := torus_cov_bound ht ha hb w o hk hh.le (d:=m) (x:=x) (y:=0)
    (by omega) (by omega)
  rw [move_zero] at hs
  linarith only [(abs_le.mp hs).1,hm]


theorem field_trial (hk : 0 < κ) (hh : 0 < h) {v : ℝ}
    (hv : lengthRate hk hh.le (axis 0) < v) :
    ∃ (d : ℕ) (q : ℝ) (L : ℕ), 0 < d ∧ exp (-v)^d < q ∧
      ∀ {t a b : ℕ} [NeZero t] [NeZero a] [NeZero b], L < t → L < a → L < b →
        ∀ (w : Plane a b) (o : Pt t a b),
          q ≤ (lattice t w κ h).covariance (torusMove w o (d • axis 0)) o := by
  have ht := (inverse_length hk hh.le (axis 0)).eventually (gt_mem_nhds hv)
  obtain ⟨d,hd,hb⟩ := ((eventually_gt_atTop (0:ℕ)).and ht).exists
  let x := d • axis 0
  have hp : 0 < C h (cubicK κ) x 0 := (physicalCorrelation hk hh.le).pos x
  have hu : exp (-v)^d < C h (cubicK κ) x 0 := by
    rw [←exp_nat_mul,←lt_log_iff_exp_lt hp]
    change -log (C h (cubicK κ) x 0) / d < v at hb
    rw [div_lt_iff₀ (by exact_mod_cast hd : 0 < (d:ℝ))] at hb
    linarith
  obtain ⟨q,hq,hq'⟩ := exists_between hu
  obtain ⟨L,hL⟩ := persistent hk.le hh x hq'
  exact ⟨d,q,L,hd,hq,hL⟩

end FieldParity.Local.Zero
#print axioms FieldParity.Local.Zero.torus_power
#print axioms FieldParity.Local.Zero.persistent
#print axioms FieldParity.Local.Zero.field_trial

