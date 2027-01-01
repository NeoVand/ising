import Band
import Detection
import Tower
import Laplace
/-!
Composition across the analytic estimates. All the open probabilistic
inputs are listed explicitly at their use. No asymptotic amplitude or
spectral multiplicity is assumed in the main statements.
-/
noncomputable section
open Real Filter Topology Asymptotics Finset
open IsingBand IsingLaplace IsingTower
open scoped InnerProductSpace
namespace IsingBridge

variable {n : ℕ}
def sector (S : Spectrum n) (q : Mom n) := S.modes.filter (fun i => S.mom i = q)

/-- A finite number of patch tests per momentum can be represented in
any complex inner product space. The powers are the *actual* eigenvalue
powers in the finite trace. r is a squared detection margin. -/
structure Test (S : Spectrum n) (g : ℝ) (q : Mom n) where
  E : Type
  [add : NormedAddCommGroup E]
  [ip : InnerProductSpace ℂ E]
  v : S.Mode → E
  k : ℕ
  L : E →ₗ[ℂ] ℂ
  z : E
  r : ℝ
  err : ℝ
  hr : 0 < r
  sep : err < exp (-g)^k * r
  pole : ∀ x, |IsingDetection.gram (sector S q) (fun i => S.val i ^ k) v x -
                (⟪x,L x • z⟫_ℂ).re| ≤ err * ‖x‖^2
  visible : ∀ i ∈ sector S q, ∀ j ∈ sector S q, exp (-g) < S.val i →
    exp (-g) < S.val j → i ≠ j → ∀ a b : ℂ,
    r*(‖a‖^2+‖b‖^2) ≤ ‖a • v i + b • v j‖^2

attribute [instance] Test.add Test.ip

theorem sparse {S : Spectrum n} {g : ℝ} (test : ∀ q, Nonempty (Test S g q)) :
    S.Sparse g := by
  intro i hi j hj hm h1 h2
  obtain ⟨t⟩ := test (S.mom i)
  have hsi : i ∈ sector S (S.mom i) := mem_filter.mpr ⟨hi,rfl⟩
  have hsj : j ∈ sector S (S.mom i) := mem_filter.mpr ⟨hj,hm.symm⟩
  refine IsingDetection.unique (w := fun k => S.val k ^ t.k)
    (fun k hk => pow_nonneg (S.nonneg _ (mem_filter.mp hk).1) _) (by positivity)
    t.hr t.sep t.pole hsi hsj ?_ ?_ (t.visible i hsi j hsj h1 h2)
  · exact pow_le_pow_left₀ (exp_pos _).le h1.le _
  · exact pow_le_pow_left₀ (exp_pos _).le h2.le _

/-- Section 5 of the proposed extension, with the patch detection and
pole estimates explicitly left as inputs. -/
theorem estimate_of_tests {S : ∀ n, Spectrum n} {j : ℕ → ℕ} {m ε A δ C bulk : ℝ}
    {cube cyl : ℕ → ℝ}
    (hm : 0 < m) (he : 0 < ε) (hA : 0 < A) (hd : 0 < δ) (hc : 0 ≤ C)
    (hj : ∀ᶠ n : ℕ in atTop, (j n : ℝ) ≤ A * log n)
    (hs : ∀ᶠ n : ℕ in atTop, (S n).trace (j n) ≤ 1)
    (hg : ∀ᶠ n : ℕ in atTop, (S n).Gap (3*m/4))
    (ht : ∀ᶠ n : ℕ in atTop, ∀ q, Nonempty (Test (S n) (m+ε) q))
    (htrace : ∀ᶠ n : ℕ in atTop, (n : ℝ)^3 * (cube n - cyl n) = log (1 + (S n).trace n))
    (hthird : ∀ᶠ n : ℕ in atTop, |(n : ℝ)^3 * (cube n - bulk) - 3 * (S n).winding| ≤
      C * rate (m+δ) n) :
    0 < min δ (gain m ε) ∧
    ((fun n => estimate (S n) (cyl n) - bulk) =O[atTop]
      (fun n => rate (m + min δ (gain m ε)) n / (n : ℝ)^3)) :=
  band_estimator hm he hA hd hc hj hs hg (ht.mono fun _ t => sparse t) htrace hthird


def factor (w : Well) := 4 * π * w.a / 3

/-- The continuum image of the n²-mode sum after factoring out exp(-mn).
The momentum integral itself is unscaled. -/
def image (w : Well) (m : ℝ) (n : ℕ) :=
  (n:ℝ)^2 * rate m n * w.integral n / (2*π)^2

def normalized (w : Well) (m : ℝ) (p : ℕ → ℝ) (P : ℝ) (n : ℕ) :=
  factor w * (n:ℝ)^2 * (p n-P) / rate m n

lemma normalize_image (w : Well) (m : ℝ) (hn : 0 < n) :
    factor w * (3*image w m n) / ((n:ℝ)*rate m n) =
      1+w.c₁/n+w.relative n := by
  have ha := w.a_pos
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have he := rate_pos m n
  unfold factor image Well.relative
  field_simp
  ring

lemma normalize_error (w : Well) {m d C P : ℝ} {p : ℕ → ℝ}
    (hd : 0 < d) (hc : 0 ≤ C)
    (h : ∀ᶠ n : ℕ in atTop,
      |(n:ℝ)^3*(p n-P)-3*image w m n| ≤ C * rate (m+d) n) :
    (fun n => normalized w m p P n - (1+w.c₁/n)) =O[atTop]
      (fun n : ℕ => ((n:ℝ)^2)⁻¹) := by
  have hf : 0 < factor w := by unfold factor; have := w.a_pos; positivity
  have herr : (fun n => normalized w m p P n - (1+w.c₁/n+w.relative n)) =O[atTop]
      (fun n : ℕ => ((n:ℝ)^2)⁻¹) := by
    refine IsBigO.of_bound (factor w * C) ?_
    filter_upwards [h, eventually_gt_atTop 0, absorb (C := 1)
      (show m < m+d by linarith) 1] with n hn hn0 ha
    have hr : 0 < (n:ℝ) := by exact_mod_cast hn0
    have he := rate_pos m n
    simp only [one_mul, pow_one] at ha
    change (n:ℝ) * rate (m+d) n ≤ rate m n at ha
    have identity : normalized w m p P n - (1+w.c₁/n+w.relative n) =
        factor w * ((n:ℝ)^3*(p n-P)-3*image w m n) / ((n:ℝ)*rate m n) := by
      rw [← normalize_image w m hn0]
      unfold normalized
      field_simp
    rw [identity, Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos hf,
      abs_of_pos (mul_pos hr he), Real.norm_eq_abs, abs_of_pos (by positivity : 0 < ((n:ℝ)^2)⁻¹)]
    refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hn hf.le)
      (mul_pos hr he).le).trans ?_
    rw [← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity)]
    convert mul_le_mul_of_nonneg_left ha (show 0 ≤ factor w*C*n by positivity) using 1 <;> ring
  apply (herr.add w.laplace).congr' _ (EventuallyEq.refl _ _)
  filter_upwards with n
  ring


/-- Absolute leading coefficient and relative quartic correction.
The open steps are to construct the tests, the gapped section and the
local well, and to justify the grid-to-integral and winding estimates. -/
theorem amplitude_of_tests {S : ∀ n, Spectrum n} {j : ℕ → ℕ}
    {m ε A δ C bulk : ℝ} {cube : ℕ → ℝ} (w : Well)
    (hm : 0 < m) (he : 0 < ε) (hA : 0 < A) (hd : 0 < δ) (hc : 0 ≤ C)
    (hj : ∀ᶠ n : ℕ in atTop, (j n : ℝ) ≤ A * log n)
    (hs : ∀ᶠ n : ℕ in atTop, (S n).trace (j n) ≤ 1)
    (hg : ∀ᶠ n : ℕ in atTop, (S n).Gap (3*m/4))
    (ht : ∀ᶠ n : ℕ in atTop, ∀ q, Nonempty (Test (S n) (m+ε) q))
    (himage : ∀ᶠ n in atTop, |(S n).band n - image w m n| ≤ C * rate (m+δ) n)
    (hthird : ∀ᶠ n : ℕ in atTop, |(n : ℝ)^3 * (cube n - bulk) - 3 * (S n).winding| ≤
      C * rate (m+δ) n) :
    (fun n => normalized w m cube bulk n - (1+w.c₁/n)) =O[atTop]
      (fun n : ℕ => ((n:ℝ)^2)⁻¹) := by
  let d := min δ (gain m ε)
  have hpos : 0 < d := lt_min hd (gain_pos hm he)
  apply normalize_error w hpos (show 0 ≤ 4*C+6 by positivity)
  filter_upwards [hthird, himage, band_bounds hm he hA hj hs hg
    (ht.mono fun _ t => sparse t)] with n ha hb hz
  have h1 := mul_le_mul_of_nonneg_left
    (rate_anti (add_le_add_right (show d ≤ δ from min_le_left _ _) m) n) hc
  have h2 := rate_anti (add_le_add_right (show d ≤ gain m ε from min_le_right _ _) m) n
  obtain ⟨a,b⟩ := abs_le.mp ha
  obtain ⟨c,e⟩ := abs_le.mp hb
  obtain ⟨f,g⟩ := abs_le.mp hz.wind
  rw [abs_le]
  constructor <;> linarith

end IsingBridge

#print axioms IsingBridge.sparse
#print axioms IsingBridge.estimate_of_tests
#print axioms IsingBridge.normalize_image
#print axioms IsingBridge.normalize_error
#print axioms IsingBridge.amplitude_of_tests

