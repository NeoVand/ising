import PinLattice
import MassLattice

open IsingCover Finset
noncomputable section
namespace HardPin
variable {V : Type*} {u z : ℝ}

def readGas (r : V → Spin.Site) (A : Finset Spin.Site) : Spin V :=
  fun i => if r i ∈ A then false else true

def view (r : V → Spin.Site) (u z : ℝ) (s : Finset Spin.Site) : E (Spin V) where
  toFun f := Spin.mean s (Spin.gas Spin.cubic u z) (fun A => f (readGas r A))
  map_add' := by intro f g; simp [Spin.mean,Spin.raw,mul_add,sum_add_distrib,add_div]
  map_smul' := by
    intro a f
    simp only [Spin.mean,Spin.raw,Pi.smul_apply,smul_eq_mul,RingHom.id_apply,
      mul_left_comm _ a,← mul_sum,mul_div_assoc]

variable {r : V → Spin.Site} {s : Finset Spin.Site}

theorem view_prob (hu : 0 ≤ u) (hz : 0 < z) : Prob (view r u z s) where
  norm := Spin.mean_one Spin.cubic hu hz s
  mono := by
    intro f g le
    exact div_le_div_of_nonneg_right (sum_le_sum fun A _ =>
      mul_le_mul_of_nonneg_left (le _) (Spin.gas_pos Spin.cubic hu hz A).le)
        (Spin.gas_sum_pos Spin.cubic hu hz s).le

variable [DecidableEq V]

theorem read_insert (hr : Function.Injective r) (i : V) (A : Finset Spin.Site) :
    readGas r (insert (r i) A) = Function.update (readGas r A) i false := by
  ext j
  by_cases he : j=i
  · simp [he,readGas]
  · simp [he,readGas,hr.ne he]

theorem view_stationary (hr : Function.Injective r) (hu : 0 ≤ u) (hz : 0 < z)
    (i : V) (hi : r i ∈ s) (p : Spin V → ℝ) (hl : ∀ x, 0 ≤ p x) (hb : ∀ x, p x ≤ 1)
    (he : ∀ A, p (readGas r A) = Spin.heat Spin.cubic u z (r i) A) :
    Stationary i p (view r u z s) where
  lb := hl
  ub := hb
  inv f := by
    let a : Spin.Fn Spin.Site := fun A => f (Function.update (readGas r A) i true)
    let b : Spin.Fn Spin.Site := fun A => f (Function.update (readGas r A) i false) - a A
    have hi' (A : Finset Spin.Site) (_ : r i ∉ A) : b (insert (r i) A) = b A := by
      simp [b,a,read_insert hr]
    have h := Spin.heat_identity Spin.cubic hu hz hi b hi'
    have left (A : Finset Spin.Site) :
        down i p f (readGas r A) = a A + b A * Spin.heat Spin.cubic u z (r i) A := by
      unfold down a b
      rw [he]
      ring
    have right (A : Finset Spin.Site) :
        f (readGas r A) = a A + b A * Spin.single (r i) A := by
      have hx : Function.update (readGas r A) i (readGas r A i) = readGas r A :=
        Function.update_eq_self _ _
      by_cases hi : r i ∈ A
      · rw [show readGas r A i = false by simp [readGas,hi]] at hx
        simp [a,b,hx,Spin.single,Spin.hit,hi]
      · rw [show readGas r A i = true by simp [readGas,hi]] at hx
        simp [a,b,hx,Spin.single,Spin.hit,hi]
    change Spin.mean s _ (fun A => down i p f (readGas r A)) =
      Spin.mean s _ (fun A => f (readGas r A))
    simp only [Spin.raw,Pi.mul_apply] at h
    simp only [Spin.mean,Spin.raw,left,right,mul_add,sum_add_distrib,h]
end HardPin
#print axioms HardPin.view_prob
#print axioms HardPin.view_stationary

