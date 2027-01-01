import WindPins

/-!
Minimization over positive joint expectation functionals. An approximate
Hamming minimizer controls every site simultaneously, because a coupling
that resamples just one site preserves each marginal and all other costs.
-/
noncomputable section
namespace HardPin
open IsingCover Finset
variable {V : Type*}
abbrev E (X : Type*) := (X → ℝ) →ₗ[ℝ] ℝ

structure Prob (P : E V) : Prop where
  mono : Monotone P
  norm : P 1 = 1

structure Joint (P Q : E (Spin V)) (J : E (Pair V))  : Prop extends Prob J where
  left : ∀ f, J (fun t => f t.1) = P f
  right : ∀ f, J (fun t => f t.2) = Q f

def product (P Q : E (Spin V)) : E (Pair V) where
  toFun f := P (fun x => Q (fun y => f (x,y)))
  map_add' f g := by
    change P (fun x => Q ((fun y => f (x,y)) + (fun y => g (x,y)))) = _
    simp only [map_add]
    exact P.map_add _ _
  map_smul' a f := by
    change P (fun x => Q (a • (fun y => f (x,y)))) = _
    simp only [map_smul]
    exact P.map_smul _ _

theorem Prob.const {P : E V} (h : Prob P) (a : ℝ) : P (fun _ => a) = a := by
  rw [show (fun _ : V => a) = a • (1 : V → ℝ) by ext; simp, map_smul, h.norm]; simp

theorem independent {P Q : E (Spin V)} (hp : Prob P) (hq : Prob Q) :
    Joint P Q (product P Q) where
  mono := by intro f g h; exact hp.mono fun x => hq.mono fun y => h (x,y)
  norm := by change P (fun _ => Q 1) = 1; rw [hq.norm]; exact hp.norm
  left f := by change P (fun x => Q (fun _ => f x)) = _; simp only [hq.const]
  right f := hp.const (Q f)

variable [DecidableEq V]

def gap (i : V) (t : Pair V) : ℝ := if t.1 i = t.2 i then 0 else 1
def down (i : V) (p : Spin V → ℝ) (f : Spin V → ℝ) (s : Spin V) :=
  p s*f (Function.update s i false) + (1-p s)*f (Function.update s i true)

structure Stationary (i : V) (p : Spin V → ℝ) (P : E (Spin V)) : Prop where
  lb : ∀ s, 0 ≤ p s
  ub : ∀ s, p s ≤ 1
  inv : ∀ f, P (down i p f) = P f

def upd (i : V) (t : Pair V) (a b : Bool) : Pair V :=
  (Function.update t.1 i a, Function.update t.2 i b)
def step (i : V) (p : Spin V → ℝ) : (Pair V → ℝ) →ₗ[ℝ] (Pair V → ℝ) where
  toFun f t :=
    let a := p t.1
    let b := p t.2
    min a b * f (upd i t false false) + (a-min a b)*f (upd i t false true) +
    (b-min a b)*f (upd i t true false) + (1-max a b)*f (upd i t true true)
  map_add' := by intro f g; ext; simp only [Pi.add_apply]; ring
  map_smul' := by intro a f; ext; simp; ring

theorem step_left (i : V) (p : Spin V → ℝ) (f : Spin V → ℝ) :
    step i p (fun t => f t.1) = fun t => down i p f t.1 := by
  ext t
  simp [step,down,upd]
  rcases le_total (p t.1) (p t.2) with h|h
  · rw [min_eq_left h, max_eq_right h]; ring
  · rw [min_eq_right h, max_eq_left h]; ring

theorem step_right (i : V) (p : Spin V → ℝ) (f : Spin V → ℝ) :
    step i p (fun t => f t.2) = fun t => down i p f t.2 := by
  ext t
  simp [step,down,upd]
  rcases le_total (p t.1) (p t.2) with h|h
  · rw [min_eq_left h, max_eq_right h]; ring
  · rw [min_eq_right h, max_eq_left h]; ring


variable {i : V} {p : Spin V → ℝ} {P Q : E (Spin V)} {J : E (Pair V)}

theorem Joint.update (h : Joint P Q J) (a : Stationary i p P) (b : Stationary i p Q) :
    Joint P Q (J.comp (step i p)) where
  mono := by
    intro f g le
    apply h.mono
    intro t
    simp only [step,LinearMap.coe_mk, AddHom.coe_mk]
    exact add_le_add (add_le_add (add_le_add
      (mul_le_mul_of_nonneg_left (le _) (le_min (a.lb _) (a.lb _)))
      (mul_le_mul_of_nonneg_left (le _) (sub_nonneg.mpr (min_le_left _ _))))
      (mul_le_mul_of_nonneg_left (le _) (sub_nonneg.mpr (min_le_right _ _))))
      (mul_le_mul_of_nonneg_left (le _) (sub_nonneg.mpr (max_le (a.ub _) (a.ub _))))
  norm := by
    change J (step i p (fun t => (1 : Spin V → ℝ) t.1)) = 1
    rw [step_left,h.left,a.inv]
    exact (h.left 1).symm.trans h.norm
  left f := by rw [LinearMap.comp_apply,step_left,h.left,a.inv]
  right f := by rw [LinearMap.comp_apply,step_right,h.right,b.inv]

theorem step_gap (i : V) (p : Spin V → ℝ) :
    step i p (gap i) = fun t => |p t.1 - p t.2| := by
  ext t
  simp [step,gap,upd]
  rcases le_total (p t.1) (p t.2) with h|h
  · rw [min_eq_left h,abs_of_nonpos (sub_nonpos.mpr h)]; ring
  · rw [min_eq_right h,abs_of_nonneg (sub_nonneg.mpr h)]; ring

theorem step_other (i j : V) (hj : j ≠ i) (p : Spin V → ℝ) :
    step i p (gap j) = gap j := by
  ext t
  simp [step,gap,upd,Function.update_of_ne hj]
  rcases le_total (p t.1) (p t.2) with h|h
  · rw [min_eq_left h,max_eq_right h]; split_ifs <;> ring
  · rw [min_eq_right h,max_eq_left h]; split_ifs <;> ring

omit [DecidableEq V] in
theorem Joint.gapRange (h : Joint P Q J) (i : V) :
    0 ≤ J (gap i) ∧ J (gap i) ≤ 1 := by
  constructor
  · rw [← map_zero J]; apply h.mono; intro t; simp [gap]; split <;> norm_num
  · rw [← h.norm]; apply h.mono; intro t; simp [gap]; split <;> norm_num

variable [Fintype V]
def cost (J : E (Pair V)) := ∑ i, J (gap i)

theorem near (hp : Prob P) (hq : Prob Q) {ε : ℝ} (he : 0 < ε) :
    ∃ J, Joint P Q J ∧ ∀ i p, Stationary i p P → Stationary i p Q →
      J (gap i) ≤ J (fun t => |p t.1 - p t.2|) + ε := by
  let S := {r : ℝ | ∃ J, Joint P Q J ∧ cost J = r}
  have hlo : BddBelow S := ⟨0,by
    rintro _ ⟨J,h,rfl⟩
    exact sum_nonneg fun i _ => (h.gapRange i).1⟩
  have hn : S.Nonempty := ⟨_,product P Q,independent hp hq,rfl⟩
  obtain ⟨r,⟨J,h,rfl⟩,lt⟩ := exists_lt_of_csInf_lt hn (lt_add_of_pos_right (sInf S) he)
  refine ⟨J,h,?_⟩
  intro i p a b
  have l : cost J < cost (J.comp (step i p)) + ε := lt.trans_le (by
    gcongr
    exact csInf_le hlo ⟨_,h.update a b,rfl⟩)
  unfold cost at l
  rw [← add_sum_erase _ _ (mem_univ i),← add_sum_erase _ (fun j =>
    (J.comp (step i p)) (gap j)) (mem_univ i)] at l
  have he' : ∑ j ∈ univ.erase i, (J.comp (step i p)) (gap j) =
      ∑ j ∈ univ.erase i, J (gap j) := by
    refine sum_congr rfl fun j hj => ?_
    rw [LinearMap.comp_apply, step_other i j (mem_erase.mp hj).1]
  rw [he', LinearMap.comp_apply, step_gap] at l
  linarith

end HardPin

#print axioms HardPin.independent
#print axioms HardPin.Joint.update
#print axioms HardPin.near

