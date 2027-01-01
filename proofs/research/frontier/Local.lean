import Bridge
/-! From scalar spin moments and local Gram estimates to the absolute
amplitude. No convergence of a section eigenvalue to a bulk dispersion
is assumed, nor is its spin weight assumed positive. -/
open Real Filter Topology Asymptotics Finset
open IsingBand IsingBridge IsingLaplace
noncomputable section
namespace IsingLocal
variable {n : ℕ}

/-- The finite momentum correlation of a spin wave. -/
def moment (S : Spectrum n) (q : Mom n) (w : S.Mode → ℝ) (t : ℕ) :=
  ∑ i ∈ sector S q, w i * S.val i ^ t

lemma tail {S : Spectrum n} {q : Mom n} {w : S.Mode → ℝ} {g B : ℝ}
    (hs : S.Sparse g) (hw : ∀ i ∈ sector S q, 0 ≤ w i)
    (hb : ∑ i ∈ sector S q, w i ≤ B) (t : ℕ) :
    |moment S q w t - w (S.pick q) * S.rho q ^ t| ≤ B * exp (-g)^t := by
  classical
  have hp : S.pick q ∈ sector S q := mem_filter.mpr ⟨S.pick_mem q,S.pick_mom q⟩
  unfold moment Spectrum.rho
  rw [← sum_erase_eq_sub hp]
  have hsub := erase_subset (S.pick q) (sector S q)
  refine weight_tail _ _ _ (fun i hi => hw i (hsub hi)) ?_ (exp_pos _).le
    ((sum_le_sum_of_subset_of_nonneg hsub (fun i hi _ => hw i hi)).trans hb) t
  intro i hi
  obtain ⟨him,hm⟩ := mem_filter.mp (hsub hi)
  refine ⟨S.nonneg _ him,?_⟩
  by_contra! hl
  have hy := hl.trans_le (S.largest i him)
  rw [hm] at hy
  exact (mem_erase.mp hi).1 (hs i him _ (S.pick_mem q) (hm.trans (S.pick_mom q).symm) hl hy)

/-- Outside the square test the whole matrix against zero. The threshold
may differ from that in the inner square. -/
structure Dark (S : Spectrum n) (q : Mom n) (g : ℝ) where
  E : Type
  [add : NormedAddCommGroup E]
  [ip : InnerProductSpace ℂ E]
  v : S.Mode → E
  k : ℕ
  r : ℝ
  err : ℝ
  hr : 0 < r
  sep : err < exp (-g)^k * r
  small : ∀ x, |IsingDetection.gram (sector S q) (fun i => S.val i ^ k) v x| ≤ err * ‖x‖^2
  visible : ∀ i ∈ sector S q, exp (-g) ≤ S.val i → r ≤ ‖v i‖^2

attribute [instance] Dark.add Dark.ip
theorem off {S : Spectrum n} {q : Mom n} {g : ℝ} (a : Dark S q g) :
    S.rho q ≤ exp (-g) := by
  by_contra! h
  have hp : S.pick q ∈ sector S q := mem_filter.mpr ⟨S.pick_mem q,S.pick_mom q⟩
  have hn : ∀ i ∈ sector S q, 0 ≤ S.val i ^ a.k :=
    fun i hi => pow_nonneg (S.nonneg i (mem_filter.mp hi).1) _
  have ha := a.visible _ hp h.le
  have hb := IsingDetection.one_visible (L := 0) (z := 0) (v := a.v)
    hn (pow_pos (exp_pos (-g)) a.k) a.hr a.sep (by simpa using a.small)
    hp (pow_le_pow_left₀ (exp_pos _).le h.le a.k) ha
  exact hb rfl


/-- The constants in the scalar comparison can be chosen independently
of momentum and section. The inner square has pole energy at most
m+ε/2 and all residual powers have rate at least m+ε. -/
structure Control (m ε : ℝ) where
  B : ℝ
  D : ℝ
  a : ℝ
  γ : ℝ
  c : ℝ
  b : ℝ
  hB : 0 ≤ B
  hD : 0 ≤ D
  ha : 0 < a
  hγ : 0 < γ
  hc : 0 < c
  hb : 0 < b

variable {m ε : ℝ}
namespace Control
variable (p : Control m ε)
def gain := min (ε/2*p.γ) (p.c/2)
def cost := (4*p.B+2*p.D)/p.a
theorem pos (he : 0 < ε) : 0 < p.gain :=
  lt_min (mul_pos (by positivity) p.hγ) (half_pos p.hc)
theorem nonneg : 0 ≤ p.cost :=
  div_nonneg (add_nonneg (mul_nonneg (by norm_num) p.hB) (mul_nonneg (by norm_num) p.hD)) p.ha.le

structure Inner (S : Spectrum n) (q : Mom n) (x : ℝ) where
  k : ℕ
  G : ℕ → ℝ
  u : ℝ
  w : S.Mode → ℝ
  hk : p.γ * n ≤ (k:ℝ)
  hL : (m+ε/2)*k ≤ p.c/2*n
  hu : p.a ≤ u
  hx : exp (-(m+ε/2)) ≤ x
  upper : x ≤ exp (-m)
  hw : ∀ i ∈ sector S q, 0 ≤ w i
  sum : ∑ i ∈ sector S q, w i ≤ p.B
  pole : ∀ t, |G t-u*x^t| ≤ p.B * exp (-(m+ε))^t
  compare : ∀ t ≤ k+1, |G t - moment S q w t| ≤ p.D * rate p.c n

theorem near {S : Spectrum n} {q : Mom n} {x : ℝ}
    (hm : 0 < m) (he : 0 < ε) (hs : S.Sparse (m+ε)) (hg : S.Gap (3*m/4))
    (i : p.Inner S q x) : |S.rho q-x| ≤ p.cost * rate p.gain n := by
  have hy : |S.rho q| ≤ 1 := by
    rw [Spectrum.rho,abs_of_nonneg (S.nonneg _ (S.pick_mem q))]
    exact (hg _ (S.pick_mem q)).trans (exp_le_one_iff.mpr (by linarith))
  have hx := (exp_pos _).trans_le i.hx
  have h := moment_compare hx.le hy (p.ha.le.trans i.hu) p.hB
    (exp_pos _).le (exp_le_one_iff.mpr (by linarith : -(m+ε) ≤ 0))
    i.pole (tail hs i.hw i.sum) i.compare
  rw [abs_sub_comm]
  exact atom_grid p.ha i.hu i.hx p.hB p.hD (show 0 < ε/2 by positivity)
    (exp_pos _).le (by
      rw [show -(m+ε) = -(m+ε/2) + -(ε/2) by ring, exp_add]
      exact mul_le_mul_of_nonneg_right i.hx (exp_pos _).le) i.hk i.hL h


def hybrid (S : Spectrum n) (r : Mom n → ℝ) (q : Mom n) :=
  if r q = 0 then S.rho q else r q

def Input (S : Spectrum n) (r : Mom n → ℝ) :=
  ∀ q, (r q = 0 ∧ Nonempty (Dark S q (m+p.b))) ∨ Nonempty (p.Inner S q (r q))

lemma cutoff {S : Spectrum n} {r : Mom n → ℝ} (h : p.Input S r) (hn : 1 ≤ n)
    (hs : (n:ℝ)^3 ≤ exp (p.b/4*n)) :
    |grid (hybrid S r) - grid r| ≤ rate (m+p.b/2) n := by
  unfold grid
  rw [← sum_sub_distrib]
  apply (abs_sum_le_sum_abs ..).trans
  calc
    _ ≤ ∑ _q : Mom n, rate (m+p.b) n := by
      refine sum_le_sum fun q _ => ?_
      unfold hybrid
      split
      next he =>
        rcases h q with ⟨_,⟨a⟩⟩ | ⟨i⟩
        · rw [he,zero_pow (by omega : n ≠ 0),sub_zero,abs_of_nonneg
            (pow_nonneg (show 0 ≤ S.rho q from S.nonneg _ (S.pick_mem q)) n)]
          unfold rate
          rw [mul_comm,exp_nat_mul]
          exact pow_le_pow_left₀ (S.nonneg _ (S.pick_mem q)) (off a) n
        · obtain ⟨i⟩ := i
          exact ((exp_pos _).trans_le i.hx).ne' he |>.elim
      next => rw [sub_self,abs_zero]; exact (rate_pos _ _).le
    _ = (n:ℝ)^2 * rate (m+p.b) n := by simp [Mom,sq]
    _ ≤ exp (p.b/4*n) * rate (m+p.b) n := by
      refine mul_le_mul_of_nonneg_right (le_trans ?_ hs) (rate_pos _ _).le
      exact pow_le_pow_right₀ (by exact_mod_cast hn) (by decide : 2 ≤ 3)
    _ ≤ _ := by
      unfold rate
      rw [← exp_add]
      apply exp_le_exp.mpr
      nlinarith [mul_nonneg p.hb.le (Nat.cast_nonneg n : (0:ℝ) ≤ n)]

variable {S : ∀ n, Spectrum n} {r : ∀ n, Mom n → ℝ}

theorem transfer (hm : 0 < m) (he : 0 < ε)
    (hg : ∀ᶠ n : ℕ in atTop, (S n).Gap (3*m/4))
    (ht : ∀ᶠ n : ℕ in atTop, ∀ q, Nonempty (Test (S n) (m+ε) q))
    (hi : ∀ᶠ n in atTop, p.Input (S n) (r n)) :
    ∀ᶠ n in atTop, |(S n).band n - grid (r n)| ≤
      (p.cost * exp (m-p.gain/4) + 1) * rate (m+min (p.gain/2) (p.b/2)) n := by
  have hc : ∀ᶠ n in atTop, ∀ q, |hybrid (S n) (r n) q| ≤ exp (-m) ∧
      |(S n).rho q - hybrid (S n) (r n) q| ≤ p.cost * rate p.gain n := by
    filter_upwards [hg,ht,hi] with n g t i
    intro q
    rcases i q with ⟨h,⟨a⟩⟩ | ⟨a⟩
    · rw [hybrid,ite_eq_left h,sub_self,abs_zero,abs_of_nonneg
        (show 0 ≤ (S n).rho q from (S n).nonneg _ ((S n).pick_mem q))]
      exact ⟨(off a).trans (exp_le_exp.mpr (by linarith [p.hb])),
        mul_nonneg p.nonneg (rate_pos _ _).le⟩
    · obtain ⟨a⟩ := a
      have hx := (exp_pos _).trans_le a.hx
      rw [hybrid,ite_eq_right hx.ne',abs_of_pos hx]
      exact ⟨a.upper,p.near hm he (sparse t) g a⟩
  have h := grid_bound (S:=S) (r:=fun n => hybrid (S n) (r n)) (p.pos he) p.nonneg
    (hc.mono fun _ a q => (a q).1) (hc.mono fun _ a q => (a q).2)
  filter_upwards [h, hi, eventually_ge_atTop 1, cube_cost p.hb] with n a i hn hs
  rw [add_mul,one_mul]
  refine (abs_sub_le _ (grid (hybrid (S n) (r n))) _).trans (add_le_add ?_ ?_)
  · exact a.trans (mul_le_mul_of_nonneg_left
      (rate_anti (add_le_add_right (min_le_left _ _) _) n) (mul_nonneg p.nonneg (exp_pos _).le))
  · exact (p.cutoff i hn hs).trans (rate_anti (add_le_add_right (min_le_right _ _) _) n)


/-- Main conditional result. The quadrature input involves only the
local bulk pole, not a single finite-section eigenvalue. -/
theorem amplitude {j : ℕ → ℕ} {A δ C bulk : ℝ} {cube : ℕ → ℝ} (w : Well)
    (hm : 0 < m) (he : 0 < ε) (hA : 0 < A) (hd : 0 < δ) (hc : 0 ≤ C)
    (hj : ∀ᶠ n : ℕ in atTop, (j n : ℝ) ≤ A * log n)
    (hs : ∀ᶠ n : ℕ in atTop, (S n).trace (j n) ≤ 1)
    (hg : ∀ᶠ n : ℕ in atTop, (S n).Gap (3*m/4))
    (ht : ∀ᶠ n : ℕ in atTop, ∀ q, Nonempty (Test (S n) (m+ε) q))
    (hi : ∀ᶠ n in atTop, p.Input (S n) (r n))
    (hq : ∀ᶠ n in atTop, |grid (r n) - image w m n| ≤ C * rate (m+δ) n)
    (hthird : ∀ᶠ n : ℕ in atTop, |(n : ℝ)^3 * (cube n - bulk) - 3 * (S n).winding| ≤
      C * rate (m+δ) n) :
    (fun n => normalized w m cube bulk n - (1+w.c₁/n)) =O[atTop]
      (fun n : ℕ => ((n:ℝ)^2)⁻¹) := by
  let d := min (p.gain/2) (p.b/2)
  let M := p.cost * exp (m-p.gain/4) + 1
  have hp : 0 < d := lt_min (half_pos (p.pos he)) (half_pos p.hb)
  have hn : 0 ≤ M := add_nonneg (mul_nonneg p.nonneg (exp_pos _).le) zero_le_one
  apply amplitude_of_tests w hm he hA (lt_min hp hd) (add_nonneg hn hc) hj hs hg ht
  · filter_upwards [p.transfer hm he hg ht hi,hq] with n a b
    rw [add_mul]
    exact (abs_sub_le _ (grid (r n)) _).trans (add_le_add
      (a.trans (mul_le_mul_of_nonneg_left
        (rate_anti (add_le_add_right (min_le_left d δ) _) n) hn))
      (b.trans (mul_le_mul_of_nonneg_left
        (rate_anti (add_le_add_right (min_le_right d δ) _) n) hc)))
  · filter_upwards [hthird] with n a
    exact a.trans (mul_le_mul (le_add_of_nonneg_left hn)
      (rate_anti (add_le_add_right (min_le_right d δ) _) n)
      (rate_pos _ _).le (add_nonneg hn hc))

end Control
end IsingLocal
#print axioms IsingLocal.tail
#print axioms IsingLocal.off
#print axioms IsingLocal.Control.pos
#print axioms IsingLocal.Control.nonneg
#print axioms IsingLocal.Control.near
#print axioms IsingLocal.Control.cutoff
#print axioms IsingLocal.Control.transfer
#print axioms IsingLocal.Control.amplitude

