import SpinRows
import Band
import Mathlib.Analysis.Normed.Lp.PiLp

open Finset IsingBand
noncomputable section
namespace Spin

/-! # The actual conditional layer operator in the weighted quotient

One coordinate per nonconstant monomial, scaled by its cost, so the
norm on complex coordinates is the ordinary finite ℓ¹ norm. -/

abbrev Idx (T : Type) := {A : Finset T // A ≠ ∅}
abbrev Space (T : Type) := PiLp 1 (fun _ : Idx T => ℂ)

variable {T : Type} [DecidableEq T] [Fintype T]

def pack : Fn T →ₗ[ℝ] Space T where
  toFun f := WithLp.toLp 1 fun i : Idx T => ((coef f i.1 * cost i.1 : ℝ) : ℂ)
  map_add' f g := by
    apply PiLp.ext
    intro i
    simp [coef_add, add_mul]
  map_smul' c f := by
    apply PiLp.ext
    intro i
    simp [coef_smul, Complex.real_smul, mul_assoc]

omit [Fintype T] in
theorem pack_apply (f : Fn T) (i : Idx T) :
    (pack f) i = ((coef f i.1 * cost i.1 : ℝ) : ℂ) := rfl

omit [Fintype T] in
theorem pack_K (a : ℝ) : pack (K a : Fn T) = 0 := by
  apply PiLp.ext
  intro i
  rw [pack_apply]
  unfold K
  rw [coef_const]
  simp [Ne.symm i.2]

omit [Fintype T] in
theorem pack_hit (i k : Idx T) :
    (pack (hit i.1)) k = if i = k then (cost i.1 : ℂ) else 0 := by
  rw [pack_apply, coef_hit]
  by_cases h : i = k
  · simp [h]
  · have h' : i.1 ≠ k.1 := fun he => h (Subtype.ext he)
    simp [h,h']

theorem pack_bound (f : Fn T) : ‖pack f‖ ≤ size f := by
  rw [PiLp.norm_eq_of_L1]
  have he : (∑ i : Idx T, |coef f i.1| * cost i.1) ≤ size f := by
    unfold size
    rw [← sum_subtype (p := fun i : Finset T => i ≠ ∅) (univ.erase ∅)
      (by simp) (fun i => |coef f i| * cost i)]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ =>
      mul_nonneg (abs_nonneg _) (cost_pos _).le
  refine le_trans ?_ he
  refine sum_le_sum fun i _ => ?_
  rw [pack_apply, Complex.norm_real, Real.norm_eq_abs, abs_mul,
    abs_of_pos (cost_pos _)]

def op (F : Idx T → Fn T) : Space T →ₗ[ℂ] Space T where
  toFun x := ∑ i, x i • ((cost i.1)⁻¹ • pack (F i))
  map_add' x y := by simp only [PiLp.add_apply, add_smul, sum_add_distrib]
  map_smul' c x := by
    simp only [PiLp.smul_apply, RingHom.id_apply, smul_sum, smul_eq_mul, mul_smul]

theorem op_apply (F : Idx T → Fn T) (x : Space T) :
    op F x = ∑ i, x i • ((cost i.1)⁻¹ • pack (F i)) := rfl

theorem op_hit (F : Idx T → Fn T) (i : Idx T) :
    op F (pack (hit i.1)) = pack (F i) := by
  rw [op_apply, sum_eq_single i]
  · rw [pack_hit, ite_eq_left rfl, Complex.coe_smul, smul_smul,
      mul_inv_cancel₀ (cost_pos _).ne', one_smul]
  · intro j _ hj
    rw [pack_hit, ite_eq_right (Ne.symm hj), zero_smul]
  · simp

theorem op_bound (F : Idx T → Fn T) {M : ℝ}
    (h : ∀ i, ‖pack (F i)‖ ≤ M*cost i.1) (x : Space T) :
    ‖op F x‖ ≤ M*‖x‖ := by
  rw [op_apply, PiLp.norm_eq_of_L1 x, mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum ?_)
  intro i _
  have hc := cost_pos i.1
  rw [norm_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hc), mul_comm M]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  rw [inv_mul_le_iff₀ hc, mul_comm]
  exact h i

def single (i : T) : Fn T := hit {i}
def proj (T : Type) [DecidableEq T] [Fintype T] (p : ℝ) : Space T →ₗ[ℂ] Space T :=
  op fun i => jet single p i.1

theorem proj_single (p : ℝ) (i : T) : proj T p (pack (single i)) = pack (single i) := by
  let j : Idx T := ⟨{i}, singleton_ne_empty _⟩
  have he := op_hit (fun A : Idx T => jet single p A.1) j
  change proj T p (pack (single i)) = pack (jet single p {i}) at he
  rw [he]
  simp [jet]

theorem proj_jet (p : ℝ) (A : Finset T) :
    proj T p (pack (jet single p A)) = pack (jet single p A) := by
  rw [jet, map_smul, LinearMap.map_smul_of_tower, map_sum, map_sum]
  simp only [proj_single]

theorem proj_idem (p : ℝ) (x : Space T) :
    proj T p (proj T p x) = proj T p x := by
  have he : proj T p x =
      ∑ i, x i • ((cost i.1)⁻¹ • pack (jet single p i.1)) := rfl
  rw [he, map_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [map_smul, LinearMap.map_smul_of_tower, proj_jet]

theorem jet_bound {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (A : Finset T) :
    size (jet single p A) ≤ cost A := by
  induction A using Finset.induction_on with
  | empty => simp [jet, size_zero, cost]
  | @insert i A hi ih =>
    by_cases he : A = ∅
    · simp [he, jet, single, size_hit]
    have h4 : 4 ≤ cost A := by
      have h := card_pos.mpr (nonempty_iff_ne_empty.mpr he)
      exact (pow_one (4:ℝ)).symm.le.trans (pow_le_pow_right₀ (by norm_num) h)
    rw [jet_insert single p i A hi, cost_insert hi]
    refine (size_add _ _).trans ?_
    rw [size_smul, size_smul, abs_of_nonneg hp, abs_of_nonneg (pow_nonneg hp _)]
    have hx : size (single i) = 4 := by simp [single, size_hit, cost]
    rw [hx]
    linarith only [(mul_le_of_le_one_left (size_nonneg _) hp').trans ih,
      mul_le_mul_of_nonneg_right (pow_le_one₀ (n := A.card) hp hp') (show (0:ℝ) ≤ 4 by norm_num), h4]

theorem proj_contract {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (x : Space T) :
    ‖proj T p x‖ ≤ ‖x‖ := by
  unfold proj
  simpa only [one_mul] using op_bound (fun i : Idx T => jet single p i.1)
    (M := 1) (fun i => by rw [one_mul]; exact (pack_bound _).trans (jet_bound hp hp' i.1)) x

theorem op_linearize (F : Idx T → Fn T) {ℓ p M : ℝ}
    (h : ∀ i, ∃ c, size (F i - (K c + ℓ • jet single p i.1)) ≤ M*cost i.1)
    (x : Space T) : ‖op F x - ℓ • proj T p x‖ ≤ M*‖x‖ := by
  let D := fun i => F i - ℓ • jet single p i.1
  have hh : op D x = op F x - ℓ • proj T p x := by
    unfold proj
    rw [op_apply, op_apply, op_apply, smul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    unfold D
    rw [map_sub, map_smul, smul_sub, smul_sub, smul_comm (cost i.1)⁻¹ ℓ, smul_comm (x i) ℓ]
  rw [← hh]
  refine op_bound _ (fun i => ?_) x
  obtain ⟨c, hc⟩ := h i
  have ht := (pack_bound _).trans hc
  rw [map_sub, map_add, pack_K, zero_add, ← map_sub] at ht
  exact ht

/-- An interface between the free sites and the layer on which one
observes the next spin product. Each of its sites reads the corresponding
prescribed bit. Other free sites can read no bit, or any one bit. -/
structure Slab (V T : Type) [DecidableEq T] where
  net : Net V
  g : V → Fn T
  bit : localBit g
  layer : T ↪ V
  reads : ∀ j, g (layer j) = single j

variable {V : Type} [DecidableEq V] [Fintype V]

def transfer (D : Slab V T) (u z : ℝ) :=
  op fun i => moment D.net D.g u z (i.1.map D.layer)

omit [Fintype V] [DecidableEq V] [Fintype T] in
theorem layer_jet (D : Slab V T) (p : ℝ) (A : Finset T) :
    jet D.g p (A.map D.layer) = jet single p A := by
  simp only [jet, card_map, sum_map, D.reads]

theorem transfer_estimate (D : Slab V T) {p u z : ℝ}
    (hp : 0 ≤ p) (hp' : p ≤ 1) (hu : 0 ≤ u) (hz : 0 ≤ z)
    (hb : p ≤ (1-p)*z) (hs : small ((1-p)*z-p) ((1-p)*z) u ≤ 1/5) :
    Perturbs (transfer D u z) (proj T p) ((1-p)*z*u*(1-p))
      (8 * (small ((1-p)*z-p) ((1-p)*z) u)^2) := by
  refine ⟨by positivity, proj_idem _, proj_contract hp hp', fun x => op_linearize _ ?_ x⟩
  intro i
  obtain ⟨c, hc⟩ := uniform_row D.net D.bit hp hp' hu hz hb hs (i.1.map D.layer)
  rw [layer_jet, cost, card_map] at hc
  exact ⟨c, hc⟩

def readLayer (D : Slab V T) (S : Finset V) : Finset T :=
  univ.filter (fun i => D.layer i ∈ S)

def law (D : Slab V T) (u z : ℝ) : Fn T →ₗ[ℝ] Fn T where
  toFun f x := ∑ S, f (readLayer D S) * (wt D.net D.g u z x S / part D.net D.g u z x)
  map_add' f k := by
    funext x
    simp only [Pi.add_apply, add_mul, sum_add_distrib]
  map_smul' c f := by
    funext x
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_sum, mul_assoc]

theorem law_moment (D : Slab V T) (u z : ℝ) (A : Finset T) :
    law D u z (hit A) = moment D.net D.g u z (A.map D.layer) := by
  funext x
  change (∑ S, hit A (readLayer D S) * _) = _
  refine sum_congr rfl fun S _ => ?_
  have h : A ⊆ readLayer D S ↔ A.map D.layer ⊆ S := by
    constructor
    · intro hi j hj
      obtain ⟨i, hi', rfl⟩ := mem_map.mp hj
      exact (mem_filter.mp (hi hi')).2
    · intro hi j hj
      exact mem_filter.mpr ⟨mem_univ _, hi (mem_map.mpr ⟨j,hj,rfl⟩)⟩
  simp only [hit, h]

/-- The matrix constructed from monomial columns agrees on every real
observable with actual conditional expectation modulo constants. -/
theorem transfer_law (D : Slab V T) {u z : ℝ} (hu : 0 ≤ u) (hz : 0 ≤ z) (f : Fn T) :
    transfer D u z (pack f) = pack (law D u z f) := by
  have h (A : Finset T) :
      transfer D u z (pack (hit A)) = pack (law D u z (hit A)) := by
    rw [law_moment]
    by_cases ha : A = ∅
    · have hm : moment D.net D.g u z ∅ = K 1 :=
        funext (moment_empty D.net (bit_pos D.bit) hu hz)
      have hh : (hit ∅ : Fn T) = K 1 := by funext x; simp [hit,K]
      rw [ha, map_empty, hm, hh, pack_K, map_zero]
    · exact op_hit (fun i : Idx T => moment D.net D.g u z (i.1.map D.layer)) ⟨A,ha⟩
  rw [← synthesize f, map_sum, map_sum, map_sum, map_sum]
  refine sum_congr rfl fun A _ => ?_
  rw [map_smul, LinearMap.map_smul_of_tower, h, map_smul, map_smul]

end Spin

#print axioms Spin.pack_apply
#print axioms Spin.pack_K
#print axioms Spin.pack_hit
#print axioms Spin.pack_bound
#print axioms Spin.op_apply
#print axioms Spin.op_hit
#print axioms Spin.op_bound
#print axioms Spin.proj_single
#print axioms Spin.proj_jet
#print axioms Spin.proj_idem
#print axioms Spin.jet_bound
#print axioms Spin.proj_contract
#print axioms Spin.op_linearize
#print axioms Spin.layer_jet
#print axioms Spin.transfer_estimate
#print axioms Spin.law_moment
#print axioms Spin.transfer_law
