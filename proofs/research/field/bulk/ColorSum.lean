import ParityCount
noncomputable section
open IsingCover IsingCover.Graph FieldParity Real Finset
open scoped Classical
namespace FieldColor
variable {V E : Type*} (G : Graph V E) (a : Config V E)

def site (h : ℝ) : State → ℝ
  | none => cosh (2*h)
  | some false => 0
  | some true => sinh (2*h)

def q (h : ℝ) := (cosh (2*h))⁻¹
def fug (z : ℝ) (b : Bool) := if b then z else 1

theorem site_sum (h : ℝ) (x t : Bool) :
    ∑ k, site h k * allow k t * phase k x * fug (q h) t =
      field h (!x) * field h (!(xor x t)) := by
  rw [Fintype.sum_option,Fintype.sum_bool]
  have h0 := cosh_pos (2*h)
  cases x <;> cases t <;>
    simp [field,spin,site,allow,phase,ε,fug,q,← exp_add,h0.ne']
  all_goals
    simp [cosh_eq,sinh_eq,two_mul]
  all_goals ring

variable [Fintype V] [Fintype E]

def fixed := ∏ i, Sum.elim (fun v => site (G.h v)) (fun e => c (G.K e)) i (a i)

def dye (z : ℝ) (t : Spin V) := ∏ v, fug z (t v)

def factor (f : Mask E) (x t : Spin V) (i : Bonds V E) (k : State) : ℝ :=
  (Sum.elim (fun v => site (G.h v)) (fun e => c (G.K e)) i k) *
  allow k (xor (left G t i) (right G t i)) *
  phase k (xor (left G x i) (right G x i)) *
  phase k (twist f i && left G t i) *
  Sum.elim (fun v => fug (q (G.h v)) (t v)) (fun _ => 1) i

variable [DecidableEq V] [DecidableEq E]
theorem rotate_sum (f : Mask E) (x t : Spin V) {h : ℝ} (hh : ∀ v, G.h v = h) :
    G.coverWeight f (rotate (x,t)) =
    ∑ a, fixed G a * gate G a t * boundary G a x * flux G a f t * dye (q h) t := by
  have h0 : G.coverWeight f (rotate (x,t)) = ∏ i, ∑ k, factor G f x t i k := by
    rw [Fintype.prod_sum_type]
    unfold coverWeight
    congr 1
    · apply prod_congr rfl
      intro v _
      simp only [rotate,Equiv.coe_fn_mk,factor,Sum.elim_inl,left,right,twist,Bool.xor_false,
        Bool.false_and]
      have he (k : State) : phase k false = 1 := by simp [phase, ε]
      simp only [he,mul_one,site_sum]
    · apply prod_congr rfl
      intro e _
      simp only [factor,Sum.elim_inr,left,right,twist,mul_one]
      exact (edge_sum _ _ _ _ _ _).symm
  rw [h0,Fintype.prod_sum (κ:=fun _ => State)]
  apply sum_congr rfl
  intro a _
  simp only [factor,prod_mul_distrib,fixed,gate,boundary,flux]
  congr 1
  rw [Fintype.prod_sum_type]
  simp [dye,hh]


omit [DecidableEq V] [DecidableEq E] in
theorem fixed_nonneg (hk : ∀ i, 0 ≤ G.K i) (hh : ∀ v, 0 ≤ G.h v) : 0 ≤ fixed G a := by
  refine prod_nonneg fun i _ => ?_
  cases i with
  | inr e => exact c_nonneg (hk e) _
  | inl v =>
    simp only [Sum.elim_inl]
    cases a (.inl v) with
    | none => exact (cosh_pos _).le
    | some b =>
      cases b
      · exact le_rfl
      · exact c_nonneg (hh v) (some true)

def colors (f : Mask E) (z : ℝ) :=
  ∑ t : Spin V, gate G a t * flux G a f t * dye z t

omit [DecidableEq E] in
theorem signed (f : Mask E) (z : ℝ) :
    (∑ x, ∑ t, fixed G a * gate G a t * boundary G a x * flux G a f t * dye z t) =
    if FieldParity.Empty G a then
        fixed G a * (Fintype.card (Spin V):ℝ) * colors G a f z else 0 := by
  have h0 : (∑ x, boundary G a x) =
      if FieldParity.Empty G a then (Fintype.card (Spin V):ℝ) else 0 := by
    split_ifs with ha
    · simp [show ∀ x, boundary G a x = 1 from ha]
    · unfold FieldParity.Empty at ha
      push Not at ha
      obtain ⟨x,hx⟩ := ha
      simpa using kill (fun _ => 1) _ (boundary_char G a) hx (fun _ => rfl)
  calc
    _ = fixed G a * (∑ x, boundary G a x) * colors G a f z := by
      simp only [colors,Finset.mul_sum,sum_mul]
      rw [sum_comm]
      apply sum_congr rfl
      intro i _
      apply sum_congr rfl
      intro j _
      ring
    _ = _ := by rw [h0]; split <;> simp

theorem color_sum (f : Mask E) {h : ℝ} (hh : ∀ v, G.h v = h) :
    G.coverZ f = ∑ a, if FieldParity.Empty G a then
        fixed G a * (Fintype.card (Spin V):ℝ) * colors G a f (q h) else 0 := by
  rw [← base_transform]
  simp only [transform,mul_one,rotate_sum G f _ _ hh, ← signed]
  rw [sum_comm]
  simp_rw [show ∀ t : Spin V, (∑ x, ∑ a, fixed G a * gate G a t * boundary G a x *
      flux G a f t * dye (q h) t) = ∑ a, ∑ x, fixed G a * gate G a t * boundary G a x *
      flux G a f t * dye (q h) t from fun _ => sum_comm]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm
end FieldColor
#print axioms FieldColor.site_sum
#print axioms FieldColor.rotate_sum
#print axioms FieldColor.fixed_nonneg
#print axioms FieldColor.signed
#print axioms FieldColor.color_sum
