import PinCoupling
open Finset IsingCover IsingWind IsingBuffer
open scoped Classical
noncomputable section
namespace HardPin
variable {V L : Type*} [Fintype V] [Fintype L] [DecidableEq V]
  {G : Graph V L} {f : Spin V → ℝ}
def law (G : Graph V L) (f : Spin V → ℝ) : E (Spin V) where
  toFun g := (∑ s, G.weight s * f s * g s) / G.moment f
  map_add' := by intro g h; simp [mul_add,sum_add_distrib,add_div]
  map_smul' := by
    intro a g
    simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,mul_left_comm _ a,← mul_sum,mul_div_assoc]

theorem law_prob (hn : ∀ s, 0 ≤ f s) (hp : 0 < G.moment f) :
    Prob (law G f) where
  norm := by
    change (∑ s, G.weight s * f s * 1) / G.moment f = 1
    simp only [mul_one]
    exact div_self hp.ne'
  mono := by
    intro g h le
    exact div_le_div_of_nonneg_right (sum_le_sum fun s _ =>
      mul_le_mul_of_nonneg_left (le s) (mul_nonneg (G.weight_pos _).le (hn _))) hp.le

def turn (i : V) (s : Spin V) : Spin V := Function.update s i (!(s i))

omit [Fintype V] in
theorem twice (i : V) : Function.Involutive (turn i) := by
  intro s
  simp [turn]

def Odds (G : Graph V L) (i : V) (p : Spin V → ℝ) : Prop :=
  ∀ s, p s = G.weight (Function.update s i false) /
    (G.weight (Function.update s i false) + G.weight (Function.update s i true))

theorem stationary {i : V} {p : Spin V → ℝ} (ho : Odds G i p)
    (hf : ∀ s, f (turn i s) = f s) : Stationary i p (law G f) where
  lb s := by rw [ho s]; exact div_nonneg (G.weight_pos _).le (add_pos (G.weight_pos _) (G.weight_pos _)).le
  ub s := by
    rw [ho s, div_le_iff₀ (add_pos (G.weight_pos _) (G.weight_pos _)),one_mul]
    exact le_add_of_nonneg_right (G.weight_pos _).le
  inv g := by
    let R := fun s => G.weight s * f s * (down i p g s - g s)
    have step (s : Spin V) : R s + R (turn i s) = 0 := by
      have e : p (turn i s) = p s := by rw [ho,ho]; simp [turn]
      have h := add_pos (G.weight_pos (Function.update s i false))
        (G.weight_pos (Function.update s i true))
      unfold R down
      rw [hf,e,ho]
      have hh : Function.update s i (s i) = s := Function.update_eq_self _ _
      cases he : s i
      · rw [he] at hh
        simp only [turn,he,Bool.not_false,Function.update_idem,hh] at *
        field_simp
        ring
      · rw [he] at hh
        simp only [turn,he,Bool.not_true,Function.update_idem,hh] at *
        field_simp
        ring
    have hzero : ∑ s, R s = 0 := by
      have hm : (∑ s, (R s + R (turn i s))) = 0 := sum_eq_zero fun s _ => step s
      have hx : (∑ s, R (turn i s)) = ∑ s,R s := Equiv.sum_comp ((twice i).toPerm) R
      rw [sum_add_distrib,hx] at hm
      linarith
    simp only [R,mul_sub,sum_sub_distrib] at hzero
    exact congrArg (· / G.moment f) (sub_eq_zero.mp hzero)

def mark (S : V → Prop) (s x : Spin V) : ℝ := if readOn S x = s then 1 else 0

theorem mark_mean (G : Graph V L) (S : V → Prop) (f : Spin V → ℝ) (s : Spin V) :
    law G f (mark S s) = shell G S f s := by
  simp [law,mark,shell,row,mul_ite]

end HardPin
#print axioms HardPin.stationary
#print axioms HardPin.mark_mean
