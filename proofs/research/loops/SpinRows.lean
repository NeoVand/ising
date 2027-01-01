import SpinStep
open Finset
noncomputable section
namespace Spin

/-! # Uniform perturbation bounds from the exact moment equations

In both regimes the projection is the linearization at the product gas.
All estimates are real and do not require complex analyticity of the
coupling or inversion of a boundary function. -/

variable {V T : Type} [DecidableEq V] [Fintype V] [DecidableEq T] [Fintype T]

def K (x : ℝ) : Fn T := fun _ => x
def refRows (p : ℝ) : Rows V T := fun A => K (p^A.card)
def jet (g : V → Fn T) (p : ℝ) (A : Finset V) : Fn T :=
  p^(A.card - 1) • ∑ i ∈ A, g i

omit [DecidableEq T] [Fintype T] [Fintype V] in
theorem jet_insert (g : V → Fn T) (p : ℝ) (i : V) (A : Finset V) (hi : i ∉ A) :
    jet g p (insert i A) = p • jet g p A + p^A.card • g i := by
  unfold jet
  rw [card_insert_of_notMem hi, Nat.add_sub_cancel, sum_insert hi, smul_add, add_comm]
  by_cases h : A = ∅
  · simp [h]
  · have he : A.card = A.card - 1 + 1 := by
      have hh := card_pos.mpr (nonempty_iff_ne_empty.mpr h)
      omega
    rw [← mul_smul, ← pow_succ', ← he]

theorem sizeK (c : ℝ) : size (K c : Fn T) = |c| := size_const _

omit [DecidableEq V] [Fintype V] in
theorem reference_size {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (A : Finset V) :
    size (refRows p A : Fn T) ≤ cost A := by
  rw [refRows, sizeK, abs_of_nonneg (pow_nonneg hp _)]
  exact (pow_le_one₀ hp hp').trans (cost_one _)

omit [DecidableEq V] [Fintype V] in
theorem reference_occ {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (A : Finset V) (h : A ≠ ∅) :
    size (refRows p A : Fn T) ≤ p * cost A := by
  rw [refRows, sizeK, abs_of_nonneg (pow_nonneg hp _)]
  have hc : 1 ≤ A.card := card_pos.mpr (nonempty_iff_ne_empty.mpr h)
  have ht := pow_le_pow_of_le_one hp hp' hc
  rw [pow_one] at ht
  exact ht.trans (le_mul_of_one_le_right hp (cost_one A))

/-- Solve the coupled linear equations for all nonempty occupancy
monomials simultaneously by maximizing the normalized error. -/
theorem deviation (G : Net V) {g : V → Fn T} (hg : localBit g)
    {p u z : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (hu : 0 ≤ u) (hz : 0 ≤ z)
    (hb : p ≤ (1-p)*z) (hs : small ((1-p)*z-p) ((1-p)*z) u ≤ 1/5) :
    ∀ A, size (moment G g u z A - refRows p A) ≤
      3 * small ((1-p)*z-p) ((1-p)*z) u * cost A := by
  let F := moment G g u z
  let R := (refRows p : Rows V T)
  let D := F - R
  let b := (1-p)*z
  let d := small (b-p) b u
  have hb0 : 0 ≤ b := hp.trans hb
  have ha0 : 0 ≤ b-p := sub_nonneg.mpr hb
  have hd : 0 ≤ d := small_pos ha0 hb0 hu
  change d ≤ 1/5 at hs
  obtain ⟨B, _, hm⟩ := exists_max_image (univ : Finset (Finset V))
    (fun A => size (D A) / cost A) univ_nonempty
  let M := size (D B) / cost B
  have hM : 0 ≤ M := div_nonneg (size_nonneg _) (cost_pos _).le
  have hD (A : Finset V) : size (D A) ≤ M*cost A :=
    (div_le_iff₀ (cost_pos A)).mp (hm A (mem_univ _))
  have hF (A : Finset V) : size (F A) ≤ (M+1)*cost A := by
    have he : F A = D A + R A := (sub_add_cancel _ _).symm
    rw [he]
    refine (size_add _ _).trans ?_
    have ht : size (R A) ≤ cost A := reference_size hp hp' A
    linarith [hD A]
  have hbound : M ≤ 3*d := by
    by_cases hB : B = ∅
    · have he : D B = 0 := by
        funext x
        simp [hB, D, F, R, K, refRows, moment_empty G (bit_pos hg) hu hz]
      unfold M
      rw [he, size_zero, zero_div]
      positivity
    obtain ⟨i, hiB⟩ := nonempty_iff_ne_empty.mpr hB
    let A := B.erase i
    have hi : i ∉ A := notMem_erase _ _
    have hBA : B = insert i A := (insert_erase hiB).symm
    have he : D B = p • D A + src G g (b-p) b u i F A := by
      change F B - R B = _
      rw [hBA]
      have ht : F (insert i A) = p • F A + src G g (b-p) b u i F A :=
        recurrence G g u z p i A hi
      rw [ht]
      funext x
      simp only [D, R, refRows, K, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Pi.sub_apply, card_insert_of_notMem hi, pow_succ]
      ring
    have hsource : size (src G g (b-p) b u i F A) ≤ 5*d*(M+1)*cost A :=
      src_bound ha0 hb0 hu G hg i A (by positivity) hF
    have ht : size (D B) ≤ (M+5*d*(M+1))*cost A := by
      rw [he]
      refine (size_add _ _).trans ?_
      rw [size_smul, abs_of_nonneg hp]
      have h₁ := mul_le_of_le_one_left (size_nonneg (D A)) hp'
      linarith only [h₁, hD A, hsource]
    have he' : M*cost B = size (D B) := div_mul_cancel₀ _ (cost_pos _).ne'
    rw [← he', hBA, cost_insert hi] at ht
    have hh : 4*M ≤ M+5*d*(M+1) := by
      apply le_of_mul_le_mul_right _ (cost_pos A)
      linarith only [ht]
    linarith [mul_le_mul_of_nonneg_right hs hM]
  exact fun A => (hD A).trans (mul_le_mul_of_nonneg_right hbound (cost_pos A).le)

omit [DecidableEq T] [Fintype T] [Fintype V] in
theorem ref_extra_const (G : Net V) (u p : ℝ) (i : V) (A : Finset V) :
    ∃ c : ℝ, extra G u i (refRows p : Rows V T) A = K c := by
  refine ⟨extra G u i (refRows p : Rows V T) A ∅, ?_⟩
  funext x
  simp only [extra, K, Finset.sum_apply, diff, Pi.smul_apply, Pi.sub_apply, refRows]

omit [Fintype V] in
theorem first_source (G : Net V) {g : V → Fn T} (hg : localBit g)
    {b p u : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (hu : 0 ≤ u) (hb : p ≤ b)
    (i : V) (A : Finset V) (hi : i ∉ A) :
    ∃ c : ℝ, size (src G g (b-p) b u i (refRows p) A -
      (K c + (b*u*(1-p)) • (p^A.card • g i))) ≤ 5 * (small (b-p) b u)^2 * cost A := by
  let R := (refRows p : Rows V T)
  let d := small (b-p) b u
  have hb0 := hp.trans hb
  have hd : 0 ≤ d := small_pos (sub_nonneg.mpr hb) hb0 hu
  have hx : 0 ≤ bump u := bump_pos hu
  have h₁ : 4*(b*u) ≤ d := by
    unfold d small
    linarith [mul_nonneg hb0 hx, mul_nonneg (mul_nonneg hb0 hu) hx]
  have h₂ : p * bump u ≤ d := by
    unfold d small
    linarith [mul_le_mul_of_nonneg_right hb hx, mul_nonneg hb0 hu, mul_nonneg (mul_nonneg hb0 hu) hx]
  have hr : diff i R A = K ((1-p)*p^A.card) := by
    funext x
    simp only [R, diff, refRows, Pi.sub_apply, K, card_insert_of_notMem hi, pow_succ]
    ring
  obtain ⟨e, he⟩ := ref_extra_const (T := T) G u p i A
  let c := (b-p)*((1-p)*p^A.card) + b*e
  refine ⟨c, ?_⟩
  have hf : src G g (b-p) b u i R A - (K c + (b*u*(1-p)) • (p^A.card • g i)) =
      (b*u) • (g i * extra G u i R A) := by
    change extra G u i R A = _ at he
    unfold src
    rw [hr, he]
    funext x
    simp only [c, K, Pi.sub_apply, Pi.add_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [hf, size_smul, abs_of_nonneg (mul_nonneg hb0 hu)]
  have hx' : size (extra G u i R A) ≤ 5*p*cost A*bump u :=
    extra_bound hp hu G i A (reference_occ hp hp')
  calc
    _ ≤ (b*u) * (4*(5*p*cost A*bump u)) := mul_le_mul_of_nonneg_left
      ((bit_mul hg i _).trans (mul_le_mul_of_nonneg_left hx' (by norm_num))) (by positivity)
    _ = 5*(4*(b*u))*(p*bump u)*cost A := by ring
    _ ≤ 5*d*d*cost A := by have := cost_pos A; gcongr
    _ = _ := by unfold d; ring

/-- A bound uniform in the full graph size, in the set of prescribed
neighbors and in the monomial. Arbitrary constants can be discarded
on the quotient. -/
theorem uniform_row (G : Net V) {g : V → Fn T} (hg : localBit g)
    {p u z : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (hu : 0 ≤ u) (hz : 0 ≤ z)
    (hb : p ≤ (1-p)*z) (hs : small ((1-p)*z-p) ((1-p)*z) u ≤ 1/5)
    (A : Finset V) :
    ∃ c : ℝ, size (moment G g u z A -
      (K c + ((1-p)*z*u*(1-p)) • jet g p A)) ≤
      8 * (small ((1-p)*z-p) ((1-p)*z) u)^2 * cost A := by
  let F := moment G g u z
  let R := (refRows p : Rows V T)
  let b := (1-p)*z
  let d := small (b-p) b u
  let ℓ := b*u*(1-p)
  have hb0 : 0 ≤ b := hp.trans hb
  have ha0 : 0 ≤ b-p := sub_nonneg.mpr hb
  have hd : 0 ≤ d := small_pos ha0 hb0 hu
  have hD (D : Finset V) : size ((F-R) D) ≤ 3*d*cost D :=
    deviation G hg hp hp' hu hz hb hs D
  induction A using Finset.induction_on with
  | empty =>
    refine ⟨1, ?_⟩
    have he : moment G g u z ∅ = K 1 :=
      funext (moment_empty G (bit_pos hg) hu hz)
    simp only [he, jet, sum_empty, smul_zero, add_zero, sub_self, size_zero]
    exact mul_nonneg (by positivity) (cost_pos _).le
  | @insert i A hi ih =>
    obtain ⟨c, hc⟩ := ih
    obtain ⟨c', hc'⟩ := first_source G hg hp hp' hu hb i A hi
    refine ⟨p*c+c', ?_⟩
    have ht : size (src G g (b-p) b u i (F-R) A) ≤ 15*d^2*cost A :=
      (src_bound ha0 hb0 hu G hg i A (by positivity) hD).trans_eq (by unfold d; ring)
    have hrec : F (insert i A) = p • F A + src G g (b-p) b u i F A :=
      recurrence G g u z p i A hi
    have he : F (insert i A) - (K (p*c+c') + ℓ • jet g p (insert i A)) =
        p • (F A - (K c + ℓ • jet g p A)) + src G g (b-p) b u i (F-R) A +
          (src G g (b-p) b u i R A - (K c' + ℓ • (p^A.card • g i))) := by
      rw [hrec, jet_insert g p i A hi, src_sub]
      funext x
      simp only [K, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [he, cost_insert hi]
    refine (size_add _ _).trans ((add_le_add_left (size_add _ _) _).trans ?_)
    rw [size_smul, abs_of_nonneg hp]
    change size (F A - (K c + ℓ • jet g p A)) ≤ 8*d^2*cost A at hc
    have ht' := (mul_le_of_le_one_left (size_nonneg _) hp').trans hc
    change size (src G g (b-p) b u i R A - (K c' + ℓ • (p^A.card • g i))) ≤
      5*d^2*cost A at hc'
    change _ ≤ 8*d^2*(4*cost A)
    linarith only [ht, ht', hc', mul_nonneg (sq_nonneg d) (cost_pos A).le]

end Spin

#print axioms Spin.jet_insert
#print axioms Spin.sizeK
#print axioms Spin.reference_size
#print axioms Spin.reference_occ
#print axioms Spin.deviation
#print axioms Spin.ref_extra_const
#print axioms Spin.first_source
#print axioms Spin.uniform_row
