import OverlapProject

/-! Spin observable on the actual finite periodic square. The norm is
the stationary Hilbert norm of the transition built from the Perron
vector. The factor -2 converts occupancy into centered spin. -/
noncomputable section
open Finset Spin IsingBand FieldBand Real WindingBand
open scoped Classical
namespace SpinOverlap
variable {n : ℕ} [NeZero n] {κ h lam : ℝ} {S : Spectrum n}

structure Frame (κ h lam : ℝ) (S : Spectrum n) where
  v : Fn (Mom n)
  μ : Fn (Mom n)
  D : Decomposition S (transition (Mat n κ h) v)
  vpos : ∀ X, 0 < v X
  lpos : 0 < lam
  ev : ∀ X, evolve (Mat n κ h) v X = lam*v X
  H : StationaryForm (Mat n κ h) v μ
  basis : Complete D
  character : D.χ = fun q x => physicalGrid n q x

theorem frame (B : Data κ h (physicalGrid n) lam S) : Nonempty (Frame κ h lam S) := by
  obtain ⟨v,μ,D,hv,hl,he,hc,hd,hχ⟩ := B
  exact ⟨v,μ,D,hv,hl,he,hc,hd,hχ⟩

namespace Frame
variable (Z : Frame κ h lam S)

abbrev U := ↥(toHilbert Z.H).range

def normalization : ℂ := ((-2 / ((n:ℝ)*√(∑ X, Z.μ X)) : ℝ):ℂ)

def signal (q : Mom n) : Z.U :=
  Z.normalization • liftedEq Z.H (wave (Z.D.χ q))

def components (q : Mom n) (i : S.Mode) : Z.U :=
  Z.normalization • ((Z.D.expansion q).choose i • liftedEq Z.H (Z.D.vec i))

def covariance (q : Mom n) (t : ℕ) : ℝ :=
  (inner ℂ (Z.signal q) ((hilbertOp Z.H ^ t) (Z.signal q))).re

def weights (q : Mom n) (r : ℝ) : ℝ :=
  ‖block (sector S q) S.val (Z.components q) r‖^2

def weight (q : Mom n) := Z.weights q (S.rho q)

theorem signal_eq (q : Mom n) : Z.signal q = ∑ i ∈ sector S q, Z.components q i := by
  rw [signal,(Z.D.expansion q).choose_spec,map_sum,smul_sum]
  exact sum_congr rfl fun i _ => by rw [map_smul]; rfl

theorem component_eigen (q : Mom n) (i : S.Mode) (hi : i ∈ sector S q) :
    hilbertOp Z.H (Z.components q i) = (S.val i:ℂ) • Z.components q i := by
  rw [components,map_smul,map_smul,←intertwines,Z.D.eig i (mem_filter.mp hi).1,
    ←Complex.coe_smul,map_smul,smul_comm (S.val i : ℂ),smul_comm (S.val i : ℂ)]

theorem covariance_eq (q : Mom n) (t : ℕ) :
    Z.covariance q t = ∑ r ∈ (sector S q).image S.val, Z.weights q r * r^t := by
  have h := moments _ _ _ (hilbert_positive Z.H).isSymmetric (Z.component_eigen q)
    (Z.signal_eq q) t
  exact congrArg Complex.re h

theorem equal_plane (q : Mom n) :
    Z.covariance q 0 = ‖Z.signal q‖^2 := by
  simp [covariance, inner_self_eq_norm_sq_to_K]
  rw [←Complex.ofReal_pow,Complex.ofReal_re]

theorem variance_pos (q : Mom n) : 0 < Z.covariance q 0 := by
  have hμ : 0 < ∑ X, Z.μ X := sum_pos (fun X _ => Z.H.pos X) univ_nonempty
  have hn : 0 < (n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have hγ : Z.normalization ≠ 0 := by
    unfold normalization
    exact_mod_cast (show -2 / ((n:ℝ)*√(∑ X, Z.μ X)) ≠ 0 by
      exact div_ne_zero (by norm_num) (by positivity))
  have h₀ : Z.signal q ≠ 0 :=
    smul_ne_zero hγ ((map_ne_zero_iff (liftedEq Z.H) (liftedEq Z.H).injective).mpr
      (wave_ne (Z.D.unit q)))
  rw [Z.equal_plane]
  exact pow_pos (norm_pos_iff.mpr h₀) _

variable {m b d g C c : ℝ} {D : Dispersion n}

theorem isolation (R : Result κ h m b d g D lam S) (q : Mom n) (hq : q ∈ D.Q)
    (hw : D.ω q ≤ d) :
    exp (-g) < S.rho q ∧
    ∀ i ∈ sector S q, exp (-g) < S.val i → i = S.pick q := by
  obtain ⟨⟨j,⟨hj,hq',hj'⟩,_⟩,_⟩ := R.isolated q hq hw
  have hj'' := (below_iff (R.strict _ hj).1).mp hj'
  have hρ : exp (-g) < S.rho q := by
    rw [← hq']
    exact hj''.trans_le (S.largest _ hj)
  refine ⟨hρ,?_⟩
  intro i hi he
  obtain ⟨hi,hq⟩ := mem_filter.mp hi
  exact R.sparse _ hi _ (S.pick_mem q) (hq.trans (S.pick_mom q).symm) he hρ

theorem low (R : Result κ h m b d g D lam S) (q : Mom n) (hq : q ∈ D.Q)
    (hw : D.ω q ≤ d) :
    Z.weight q = ‖Z.components q (S.pick q)‖^2 := by
  have hx := isolation R q hq hw
  have hs : ((sector S q).filter fun i => S.val i = S.rho q) = {S.pick q} := by
    ext i
    rw [mem_filter,mem_singleton]
    constructor
    · rintro ⟨hi,he⟩
      exact hx.2 _ hi (he.symm ▸ hx.1)
    · rintro rfl
      exact ⟨in_sector _ _,rfl⟩
  rw [weight,weights,block,hs,sum_singleton]

theorem observes (R : Result κ h m b d g D lam S) (q : Mom n)
    (hq : q ∈ D.Q) (hw : D.ω q ≤ d) (f : ℕ → ℝ)
    (hl : ∀ t, 8*t ≤ n → |f t-Z.covariance q t| ≤ C * rate c n)
    (hC : Z.covariance q 0 ≤ C) :
    Sees C c b d g (D.ω q) (Z.weight q) (Z.covariance q 0) n f := by
  have h₀ : ∀ a ∈ (sector S q).image S.val, 0 ≤ a := by
    intro a ha
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
    exact S.nonneg _ (mem_filter.mp hi).1
  have hgap : ∀ a ∈ (sector S q).image S.val, a ≠ S.rho q → a ≤ exp (-g) := by
    intro a ha hne
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
    apply le_of_not_gt
    intro hgt
    exact hne (congrArg S.val ((isolation R q hq hw).2 _ hi hgt))
  have hρ : S.rho q ∈ (sector S q).image S.val := mem_image_of_mem _ (in_sector _ _)
  obtain ⟨ha,hu,hv,ht⟩ := remainder (r:=Z.weights q) (fun _ => sq_nonneg _)
    hρ h₀ hgap (Z.covariance_eq q) hC
  refine ⟨⟨ha,hu.trans hC,hw,-log (S.rho q),Z.covariance q,?_,hl,hu,hv,?_⟩,
    hu,by rw [abs_sub_comm]; exact hl 0 (by simp)⟩
  · rw [←abs_neg,neg_add,neg_neg,←sub_eq_add_neg]
    exact (R.isolated q hq hw).2
  · intro t
    have hp : 0 < S.rho q := (R.strict _ (S.pick_mem q)).1
    rw [← WindingBand.rate_pow,neg_neg,exp_log hp]
    exact ht t

end Frame
end SpinOverlap
#print axioms SpinOverlap.frame
#print axioms SpinOverlap.Frame.covariance_eq
#print axioms SpinOverlap.Frame.variance_pos
#print axioms SpinOverlap.Frame.low
#print axioms SpinOverlap.Frame.observes
