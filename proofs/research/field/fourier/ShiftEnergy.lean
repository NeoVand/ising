import ShiftClosure

/-! Uniform isolation of the physical energy branch. -/
noncomputable section
open Finset Real IsingBand FieldBand Filter
namespace WindingBand

variable {κ h b m d g : ℝ} {E : Grids} {L : ∀ n, Mom n → ℝ}
  {n : ℕ} [NeZero n] {e : Grid n} {A : Mom n → ℝ} {lam : ℝ} {S : Spectrum n}

private theorem log_upper {x y z r : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (hr : 0 ≤ r) (hl : z ≤ 2*y) (hu : x - y ≤ r) :
    log x - log y ≤ 2*r/z := by
  rw [← log_div hx.ne' hy.ne']
  refine (log_le_sub_one_of_pos (div_pos hx hy)).trans ?_
  rw [div_sub_one hy.ne', div_le_div_iff₀ hy hz]
  nlinarith only [mul_le_mul_of_nonneg_right hu hz.le, mul_le_mul_of_nonneg_right hl hr]

theorem energy_error {t x : ℝ} (hx : 0 < x) (ht : t ≤ d)
    (hsmall : 2*rate b n ≤ rate d n) (hv : |x^n - rate t n| ≤ rate b n) :
    |-log x - t| ≤ 2*rate (b-d) n / n := by
  have hn : 0 < (n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have ha := rate_anti ht n
  have hp := pow_pos hx n
  have hq := rate_pos t n
  have hr := rate_pos b n
  have hd := rate_pos d n
  obtain ⟨hu,hl⟩ := abs_le.mp hv
  have hi := log_upper hp hq hd hr.le (by linarith) hl
  have hj := log_upper hq hp hd hr.le (by linarith) (by linarith)
  have ht' : log (rate t n) = -t*n := log_exp _
  rw [ht',log_pow] at hi hj
  have he : 2*rate (b-d) n = 2*rate b n / rate d n := by
    unfold rate
    rw [mul_div_assoc,←exp_sub]
    congr 2
    ring
  rw [he,le_div_iff₀ hn,← abs_of_pos hn,← abs_mul,abs_le]
  constructor <;> linarith

theorem rate_pow (g : ℝ) (k : ℕ) : exp (-g)^k = rate g k := by
  rw [←exp_nat_mul,rate,mul_comm]

/-- In every sector there is at most one mode of energy below g. In
a sector with principal energy t at most d, the mode exists, and
its energy differs from t by at most 2 exp(-(b-d)n)/n. -/
structure Branch (b d g : ℝ) (A : Mom n → ℝ) (S : Spectrum n) : Prop where
  unique : S.Sparse g
  low : ∀ q t, A q = rate t n → t ≤ d →
    (∃! i, i ∈ S.modes ∧ S.mom i = q ∧ exp (-g) < S.val i) ∧
    |-log (S.rho q) - t| ≤ 2*rate (b-d) n / n
  high : ∀ q, A q ≤ rate d n → FieldBand.moment S q n ≤ 2*rate d n

theorem Conclusion.branch (C : Conclusion κ h b e A lam S)
    (hb : 2*rate b n ≤ rate g n) (hd : 3*rate g n ≤ rate d n) :
    Branch b d g A S := by
  have hg := rate_pos g n
  have hu := sparse S (rate_pos b n).le (by rw [rate_pow]; exact hb)
    C.first C.second (NeZero.ne n)
  refine ⟨hu,?_,?_⟩
  · intro q t hq ht
    have h₁ := C.leading q
    rw [hq] at h₁
    have hpos : exp (-g) < S.rho q := by
      by_contra! hle
      have hp := pow_le_pow_left₀ (S.nonneg _ (S.pick_mem q)) hle n
      rw [rate_pow] at hp
      change S.rho q ^ n ≤ rate g n at hp
      linarith only [hp,hg,hb,hd,(abs_le.mp h₁).1,rate_anti ht n]
    refine ⟨⟨S.pick q,⟨S.pick_mem q,S.pick_mom q,hpos⟩,?_⟩,
      energy_error ((exp_pos _).trans hpos) ht (by linarith) h₁⟩
    rintro i ⟨hi,hq',hv⟩
    exact hu i hi _ (S.pick_mem q) (hq'.trans (S.pick_mom q).symm) hv hpos
  · intro q hq
    linarith only [hg,hb,hd,hq,(abs_le.mp (C.first q)).2]

theorem physical_branch (hκ : 0 < κ) (hmb : m < b) (hb : b < 2*m)
    (hdg : d < g) (hgb : g < b) (B : Input κ h m b E L) :
    ∃ (s : ∀ n, Spectrum n) (l : ℕ → ℝ), ∀ᶠ n : ℕ in atTop, ∀ [NeZero n],
      Conclusion κ h b (E n) (L n) (l n) (s n) ∧ Branch b d g (L n) (s n) := by
  obtain ⟨s,l,H⟩ := from_deficits hκ hmb hb B
  refine ⟨s,l,?_⟩
  filter_upwards [H,IsingTower.absorb (C:=2) hgb 0,IsingTower.absorb (C:=3) hdg 0]
    with n h₁ h₂ h₃
  intro _
  rw [pow_zero,mul_one] at h₂ h₃
  exact ⟨h₁,Conclusion.branch h₁ h₂ h₃⟩

end WindingBand
#print axioms WindingBand.energy_error
#print axioms WindingBand.rate_pow
#print axioms WindingBand.Conclusion.branch
#print axioms WindingBand.physical_branch
