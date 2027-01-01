import Cover
import Mathlib.Analysis.Real.Sqrt

/-!
# From total variation at a shell to uniform relative error

Four finite shell laws are compared. The first is unconditioned,
the others condition on a left event, a right event or both. The only
small parameters are their total variation distances from the first.
The constants never use the minimum probability of a spin pattern.
-/

noncomputable section
namespace IsingBuffer

variable {S : Type*} [Fintype S]

def Law (p : S → ℝ) := (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1
def TV (p q : S → ℝ) := (∑ i, |p i - q i|) / 2

theorem TV_nonneg (p q : S → ℝ) : 0 ≤ TV p q :=
  div_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) (by norm_num)

theorem overlap {p q : S → ℝ} (hp : Law p) (hq : Law q) :
    ∑ i, min (p i) (q i) = 1 - TV p q := by
  have h (i : S) : 2 * min (p i) (q i) = p i + q i - |p i - q i| := by
    rcases le_total (p i) (q i) with h|h
    · rw [min_eq_left h,abs_of_nonpos (by linarith)]
      ring
    · rw [min_eq_right h,abs_of_nonneg (by linarith)]
      ring
  have hh := Fintype.sum_congr _ _ h
  rw [← Finset.mul_sum,Finset.sum_sub_distrib,Finset.sum_add_distrib,hp.2,hq.2] at hh
  unfold TV
  linarith

private theorem point_lower {u x y z r : ℝ} (hu : 0 ≤ u) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hz : 0 ≤ z) (hr : 0 ≤ r) (he : x*y = r*u*z) :
    min u x + min u y - u ≤ r*z := by
  rcases hu.eq_or_lt with eq | pos
  · rw [← eq,min_eq_left hx,min_eq_left hy]
    simpa using mul_nonneg hr hz
  have ha := sub_nonneg.mpr (min_le_left u x)
  have hb := sub_nonneg.mpr (min_le_left u y)
  have hc := mul_le_mul (min_le_right u x) (min_le_right u y) (le_min hu hy) hx
  apply le_of_mul_le_mul_left _ pos
  nlinarith only [he,hc,mul_nonneg ha hb]

private theorem point_upper {u x y z r : ℝ} (hu : 0 ≤ u) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hz : 0 ≤ z) (hr : 0 ≤ r) (he : x*y = r*u*z) :
    2 * Real.sqrt r * min u z ≤ x+y := by
  have hm : min u z ^ 2 ≤ u*z := by
    rw [sq]
    exact mul_le_mul (min_le_left _ _) (min_le_right _ _) (le_min hu hz) hu
  apply le_of_sq_le_sq _ (add_nonneg hx hy)
  rw [mul_pow,mul_pow,Real.sq_sqrt hr]
  nlinarith only [he,sq_nonneg (x-y),mul_le_mul_of_nonneg_left hm hr]

/-- Upper and lower bounds use different TV inputs. Only the doubly
conditioned law is needed in the upper bound. -/
theorem shell_bounds {p a b c : S → ℝ} (hp : Law p) (ha : Law a) (hb : Law b) (hc : Law c)
    {r : ℝ} (hr : 0 ≤ r) (he : ∀ i, a i * b i = r * p i * c i) :
    1 - TV p a - TV p b ≤ r ∧ Real.sqrt r * (1 - TV p c) ≤ 1 := by
  have hlo := Finset.sum_le_sum (s:=Finset.univ) fun i _ =>
    point_lower (hp.1 i) (ha.1 i) (hb.1 i) (hc.1 i) hr (he i)
  have hhi := Finset.sum_le_sum (s:=Finset.univ) fun i _ =>
    point_upper (hp.1 i) (ha.1 i) (hb.1 i) (hc.1 i) hr (he i)
  rw [Finset.sum_sub_distrib,Finset.sum_add_distrib,overlap hp ha,overlap hp hb,hp.2,
    ← Finset.mul_sum,hc.2] at hlo
  rw [← Finset.mul_sum,overlap hp hc,Finset.sum_add_distrib,ha.2,hb.2] at hhi
  constructor <;> linarith

/-- If each of the three TV errors is at most δ ≤ 1/4, the relative
error is at most 4δ. No square-root loss in the error exponent. -/
theorem shell_relative {p a b c : S → ℝ} (hp : Law p) (ha : Law a) (hb : Law b) (hc : Law c)
    {r δ : ℝ} (hr : 0 ≤ r) (he : ∀ i, a i * b i = r * p i * c i)
    (hδ : δ ≤ 1/4) (h1 : TV p a ≤ δ) (h2 : TV p b ≤ δ) (h3 : TV p c ≤ δ) :
    |r - 1| ≤ 4 * δ := by
  obtain ⟨lo,hi⟩ := shell_bounds hp ha hb hc hr he
  have hz := (TV_nonneg p a).trans h1
  have hu : Real.sqrt r * (1-δ) ≤ 1 :=
    (mul_le_mul_of_nonneg_left (sub_le_sub_left h3 _) (Real.sqrt_nonneg _)).trans hi
  have hs := (sq_le_sq₀ (mul_nonneg (Real.sqrt_nonneg r) (show 0 ≤ 1-δ by linarith))
    zero_le_one).mpr hu
  rw [mul_pow,Real.sq_sqrt hr,one_pow] at hs
  have hk : 1 ≤ (1+4*δ)*(1-δ)^2 := by
    have hm : 0 ≤ 2-7*δ+4*δ^2 := by nlinarith [sq_nonneg δ]
    nlinarith only [mul_nonneg hz hm]
  have hu' := le_of_mul_le_mul_right (hs.trans hk) (sq_pos_of_pos (show 0 < 1-δ by linarith))
  rw [abs_le]
  constructor <;> linarith

/-! ## Finite shell models with two conditionally independent sides -/

structure Model (S X Y : Type*) where
  l : S → X → ℝ
  r : S → Y → ℝ
  lpos : ∀ s x, 0 < l s x
  rpos : ∀ s y, 0 < r s y

/-- Indicator functions and nonnegative randomized tests with positive
support are both allowed. -/
structure Test (X : Type*) where
  val : X → ℝ
  nonneg : ∀ x, 0 ≤ val x
  supported : ∃ x, 0 < val x

def all (X : Type*) [Nonempty X] : Test X where
  val _ := 1
  nonneg _ := zero_le_one
  supported := ⟨Classical.arbitrary X,zero_lt_one⟩

def pin {X : Type*} [DecidableEq X] (x : X) : Test X where
  val y := if y=x then 1 else 0
  nonneg y := by split <;> norm_num
  supported := ⟨x,by simp⟩

namespace Model
variable {X Y : Type*} [Fintype X] [Fintype Y] (M : Model S X Y)

/-- Sum over the two sides at a fixed shell state s. -/
def row (A : Test X) (B : Test Y) (s : S) :=
  (∑ x, M.l s x * A.val x) * ∑ y, M.r s y * B.val y

def Z (A : Test X) (B : Test Y) := ∑ s, M.row A B s
def shell (A : Test X) (B : Test Y) (s : S) := M.row A B s / M.Z A B

omit [Fintype S] in
theorem row_pos (A : Test X) (B : Test Y) (s : S) : 0 < M.row A B s := by
  obtain ⟨x,hx⟩ := A.supported
  obtain ⟨y,hy⟩ := B.supported
  exact mul_pos
    (Finset.sum_pos' (fun i _ => mul_nonneg (M.lpos s i).le (A.nonneg i))
      ⟨x,Finset.mem_univ _,mul_pos (M.lpos s x) hx⟩)
    (Finset.sum_pos' (fun i _ => mul_nonneg (M.rpos s i).le (B.nonneg i))
      ⟨y,Finset.mem_univ _,mul_pos (M.rpos s y) hy⟩)

variable [Nonempty S]

theorem Z_pos (A : Test X) (B : Test Y) : 0 < M.Z A B :=
  Finset.sum_pos (fun s _ => M.row_pos A B s) Finset.univ_nonempty

theorem shell_law (A : Test X) (B : Test Y) : Law (M.shell A B) := by
  refine ⟨fun s => (div_pos (M.row_pos A B s) (M.Z_pos A B)).le,?_⟩
  simp only [shell,div_eq_mul_inv,← Finset.sum_mul]
  exact mul_inv_cancel₀ (M.Z_pos A B).ne'

variable [Nonempty X] [Nonempty Y]

def prob (A : Test X) (B : Test Y) := M.Z A B / M.Z (all X) (all Y)
def given (A : Test X) (B : Test Y) := M.Z A B / M.Z (all X) B
def ratio (A : Test X) (B : Test Y) :=
  M.Z A B * M.Z (all X) (all Y) / (M.Z A (all Y) * M.Z (all X) B)

theorem prob_pos (A : Test X) (B : Test Y) : 0 < M.prob A B :=
  div_pos (M.Z_pos A B) (M.Z_pos _ _)

theorem ratio_pos (A : Test X) (B : Test Y) : 0 < M.ratio A B :=
  div_pos (mul_pos (M.Z_pos _ _) (M.Z_pos _ _)) (mul_pos (M.Z_pos _ _) (M.Z_pos _ _))

theorem shell_identity (A : Test X) (B : Test Y) (s : S) :
    M.shell A (all Y) s * M.shell (all X) B s =
    M.ratio A B * M.shell (all X) (all Y) s * M.shell A B s := by
  have h₀ := M.Z_pos (all X) (all Y)
  have h₁ := M.Z_pos A B
  unfold shell ratio
  field_simp
  unfold row
  ring

theorem conditional_ratio (A : Test X) (B : Test Y) :
    M.given A B = M.ratio A B * M.prob A (all Y) := by
  have h₀ := M.Z_pos (all X) (all Y)
  have h₁ := M.Z_pos A (all Y)
  unfold given ratio prob
  field_simp

theorem joint_ratio (A : Test X) (B : Test Y) :
    M.prob A B = M.ratio A B * (M.prob A (all Y) * M.prob (all X) B) := by
  have h₀ := M.Z_pos (all X) (all Y)
  have h₁ := M.Z_pos A (all Y)
  have h₂ := M.Z_pos (all X) B
  unfold ratio prob
  field_simp

/-- The only mixing input. -/
structure Mixing (A : Test X) (B : Test Y) (δ : ℝ) : Prop where
  left : TV (M.shell (all X) (all Y)) (M.shell A (all Y)) ≤ δ
  right : TV (M.shell (all X) (all Y)) (M.shell (all X) B) ≤ δ
  both : TV (M.shell (all X) (all Y)) (M.shell A B) ≤ δ

theorem ratio_error {A : Test X} {B : Test Y} {δ : ℝ} (hδ : δ ≤ 1/4)
    (h : M.Mixing A B δ) : |M.ratio A B - 1| ≤ 4*δ :=
  shell_relative (M.shell_law _ _) (M.shell_law _ _) (M.shell_law _ _) (M.shell_law _ _)
    (M.ratio_pos A B).le (M.shell_identity A B) hδ h.left h.right h.both

theorem conditional_error {A : Test X} {B : Test Y} {δ : ℝ} (hδ : δ ≤ 1/4)
    (h : M.Mixing A B δ) :
    |M.given A B - M.prob A (all Y)| ≤ 4*δ * M.prob A (all Y) := by
  rw [M.conditional_ratio,← sub_one_mul,abs_mul,abs_of_pos (M.prob_pos A (all Y))]
  exact mul_le_mul_of_nonneg_right (M.ratio_error hδ h) (M.prob_pos _ _).le

theorem joint_error {A : Test X} {B : Test Y} {δ : ℝ} (hδ : δ ≤ 1/4)
    (h : M.Mixing A B δ) :
    |M.prob A B - M.prob A (all Y) * M.prob (all X) B| ≤
      4*δ * (M.prob A (all Y) * M.prob (all X) B) := by
  have hp := mul_pos (M.prob_pos A (all Y)) (M.prob_pos (all X) B)
  rw [M.joint_ratio,← sub_one_mul,abs_mul,abs_of_pos hp]
  exact mul_le_mul_of_nonneg_right (M.ratio_error hδ h) hp.le

end Model

/-! ## Averaging over a common boundary and comparing local draws -/

theorem weighted_error {p q w : S → ℝ} {ε : ℝ}
    (hw : ∀ i, 0 ≤ w i) (he : ∀ i, |q i-p i| ≤ ε*p i) :
    |(∑ i, w i*q i) - (∑ i, w i*p i)| ≤ ε * ∑ i, w i*p i := by
  rw [← Finset.sum_sub_distrib,Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  apply Finset.sum_le_sum
  intro i _
  rw [← mul_sub,abs_mul,abs_of_nonneg (hw i),mul_left_comm ε]
  exact mul_le_mul_of_nonneg_left (he i) (hw i)

theorem mixture_error {w q : S → ℝ} {p ε : ℝ} (hw : Law w)
    (he : ∀ i, |q i - p| ≤ ε*p) :
    |(∑ i, w i*q i)-p| ≤ ε*p := by
  have h := weighted_error (p:=fun _ => p) hw.1 he
  simpa [← Finset.sum_mul,hw.2] using h

namespace Model

variable {X Y : Type*} [Fintype X] [Fintype Y] [Nonempty S] [Nonempty X] [Nonempty Y]
  [DecidableEq Y] (M : Model S X Y)

omit [Nonempty S] [Nonempty X] in
theorem sum_right (A : Test X) : ∑ y, M.Z A (pin y) = M.Z A (all Y) := by
  unfold Z
  rw [Finset.sum_comm]
  apply Fintype.sum_congr
  intro s
  simp [row,pin,all,← Finset.mul_sum]

def outer (y : Y) := M.prob (all X) (pin y)

theorem outer_law : Law M.outer := by
  refine ⟨fun y => (M.prob_pos _ _).le,?_⟩
  simp only [outer,prob,div_eq_mul_inv,← Finset.sum_mul,M.sum_right]
  exact mul_inv_cancel₀ (M.Z_pos _ _).ne'

theorem mixture (A : Test X) :
    (∑ y, M.outer y * M.given A (pin y)) = M.prob A (all Y) := by
  have he (y : Y) : M.outer y * M.given A (pin y) = M.prob A (pin y) := by
    have h := M.Z_pos (all X) (pin y)
    unfold outer prob given
    field_simp
  simp_rw [he,prob,div_eq_mul_inv,← Finset.sum_mul,sum_right]

/-- The outer law may change arbitrarily. Only the reference system
needs the three shell estimates. -/
theorem change_boundary {T : Type*} [Fintype T] [Nonempty T]
    (N : Model T X Y) (A : Test X) {δ : ℝ} (hδ : δ ≤ 1/4)
    (hm : ∀ y, M.Mixing A (pin y) δ)
    (hc : ∀ y, M.given A (pin y) = N.given A (pin y)) :
    |N.prob A (all Y)-M.prob A (all Y)| ≤ 4*δ * M.prob A (all Y) := by
  rw [← N.mixture A]
  apply mixture_error N.outer_law
  intro y
  rw [← hc]
  exact M.conditional_error hδ (hm y)

variable [DecidableEq X]

def inner (x : X) := M.prob (pin x) (all Y)

omit [Nonempty S] [Nonempty Y] [DecidableEq Y] in
theorem sum_left (B : Test Y) : ∑ x, M.Z (pin x) B = M.Z (all X) B := by
  unfold Z
  rw [Finset.sum_comm]
  apply Fintype.sum_congr
  intro s
  simp [row,pin,all,← Finset.sum_mul]

omit [DecidableEq Y] in
theorem inner_law : Law M.inner := by
  refine ⟨fun x => (M.prob_pos _ _).le,?_⟩
  simp only [inner,prob,div_eq_mul_inv,← Finset.sum_mul,M.sum_left]
  exact mul_inv_cancel₀ (M.Z_pos _ _).ne'

omit [Nonempty S] [Nonempty Y] in
/-- Proportionality of the unnormalized weights at fixed exterior
pins suffices for the required common conditional law. -/
theorem common_conditional {T : Type*} [Fintype T]
    (N : Model T X Y) (y : Y) (k : ℝ) (hk : 0 < k)
    (h : ∀ x, N.Z (pin x) (pin y) = k * M.Z (pin x) (pin y)) (x : X) :
    M.given (pin x) (pin y) = N.given (pin x) (pin y) := by
  have he : N.Z (all X) (pin y) = k * M.Z (all X) (pin y) := by
    rw [← N.sum_left,← M.sum_left,Finset.mul_sum]
    exact Fintype.sum_congr _ _ h
  unfold given
  rw [h,he,mul_div_mul_left _ _ hk.ne']

end Model

/-- Pointwise comparison of two independent draws. -/
theorem product_error {p q r s ε : ℝ} (hp : 0 ≤ p) (hs : 0 ≤ s)
    (hε : 0 ≤ ε) (ha : |q-p| ≤ ε*p) (hb : |s-r| ≤ ε*r) :
    |q*s - p*r| ≤ (2*ε+ε^2)*(p*r) := by
  have hu : s ≤ (1+ε)*r := by linarith [(abs_le.mp hb).2]
  calc
    _ = |(q-p)*s + p*(s-r)| := by congr 1; ring
    _ ≤ |q-p| * s + p*|s-r| := by
      simpa [abs_mul,abs_of_nonneg hs,abs_of_nonneg hp] using abs_add_le ((q-p)*s) (p*(s-r))
    _ ≤ ε*p*((1+ε)*r) + p*(ε*r) := by
      exact add_le_add (mul_le_mul ha hu hs (mul_nonneg hε hp)) (mul_le_mul_of_nonneg_left hb hp)
    _ = _ := by ring

/-- Any nonnegative response to the two sampled patterns. For a bond
event the response is its conditional probability given the two patterns. -/
def replica {X : Type*} [Fintype X] (p : X → ℝ) (K : X → X → ℝ) :=
  ∑ t : X × X, K t.1 t.2 * (p t.1 * p t.2)

theorem replica_nonneg {X : Type*} [Fintype X] {p : X → ℝ} (hp : Law p)
    {K : X → X → ℝ} (hk : ∀ x y, 0 ≤ K x y) : 0 ≤ replica p K :=
  Finset.sum_nonneg fun t _ => mul_nonneg (hk t.1 t.2) (mul_nonneg (hp.1 _) (hp.1 _))

theorem replica_error {X : Type*} [Fintype X] {p q : X → ℝ} (hp : Law p) (hq : Law q)
    {ε : ℝ} (hε : 0 ≤ ε) (he : ∀ x, |q x - p x| ≤ ε*p x)
    {K : X → X → ℝ} (hk : ∀ x y, 0 ≤ K x y) :
    |replica q K - replica p K| ≤ (2*ε+ε^2) * replica p K :=
  weighted_error (S:=X × X) (ε:=2*ε+ε^2) (w:=fun t : X × X => K t.1 t.2)
    (p:=fun t : X × X => p t.1 * p t.2) (q:=fun t : X × X => q t.1 * q t.2)
    (fun t => hk t.1 t.2) (fun t : X × X => product_error (hp.1 t.1) (hq.1 t.2) hε (he t.1) (he t.2))

namespace Model
variable {T X Y : Type*} [Fintype T] [Fintype X] [Fintype Y] [Nonempty S]
  [Nonempty T] [Nonempty X] [Nonempty Y] [DecidableEq X] [DecidableEq Y]

/-- Uniform comparison of patch events in two replicas, with arbitrary
common conditional draws, after changing the exterior law. -/
theorem replica_comparison (M : Model S X Y) (N : Model T X Y)
    {δ : ℝ} (hz : 0 ≤ δ) (hδ : δ ≤ 1/4)
    (hm : ∀ x y, M.Mixing (pin x) (pin y) δ)
    (hc : ∀ x y, M.given (pin x) (pin y) = N.given (pin x) (pin y))
    {K : X → X → ℝ} (hk : ∀ x y, 0 ≤ K x y) :
    |replica N.inner K - replica M.inner K| ≤ 12*δ * replica M.inner K := by
  have he (x : X) : |N.inner x-M.inner x| ≤ 4*δ * M.inner x :=
    M.change_boundary N (pin x) hδ (hm x) (hc x)
  refine (replica_error M.inner_law N.inner_law (by positivity) he hk).trans ?_
  apply mul_le_mul_of_nonneg_right _ (replica_nonneg M.inner_law hk)
  nlinarith [mul_nonneg hz (sub_nonneg.mpr hδ)]

end Model

/-! ## The separator property for the actual Ising Hamiltonian -/

open IsingCover

namespace Ising

variable {X S Y E : Type*}

abbrev Site (X S Y : Type*) := X ⊕ S ⊕ Y

def pack (x : Spin X) (s : Spin S) (y : Spin Y) : Spin (Site X S Y) :=
  Sum.elim x (Sum.elim s y)

def split (X S Y : Type*) : Spin (Site X S Y) ≃ Spin S × Spin X × Spin Y where
  toFun a := (fun v => a (.inr (.inl v)),fun v => a (.inl v),fun v => a (.inr (.inr v)))
  invFun p := pack p.2.1 p.1 p.2.2
  left_inv a := by
    funext v
    rcases v with v|v|v <;> rfl
  right_inv _ := rfl

/-- The shell separates the two sides if no edge directly joins them. -/
def allowed : Site X S Y → Site X S Y → Prop
  | .inl _, .inr (.inr _) => False
  | .inr (.inr _), .inl _ => False
  | _, _ => True

def Separates (G : Graph (Site X S Y) E) := ∀ e, allowed (G.src e) (G.dst e)

theorem field_separate (h : ℝ) (v : Site X S Y) (x x' : Spin X) (s : Spin S) (y y' : Spin Y) :
    field h (pack x s y v) * field h (pack x' s y' v) =
    field h (pack x s y' v) * field h (pack x' s y v) := by
  rcases v with v|v|v <;> simp [pack,mul_comm]

theorem edge_separate (K : ℝ) {u v : Site X S Y} (h : allowed u v)
    (x x' : Spin X) (s : Spin S) (y y' : Spin Y) :
    interaction K (pack x s y u) (pack x s y v) *
      interaction K (pack x' s y' u) (pack x' s y' v) =
    interaction K (pack x s y' u) (pack x s y' v) *
      interaction K (pack x' s y u) (pack x' s y v) := by
  rcases u with u|u|u <;> rcases v with v|v|v <;> simp [allowed,pack,mul_comm] at h ⊢

variable [Fintype X] [Fintype S] [Fintype Y] [Fintype E] (G : Graph (Site X S Y) E)

theorem weight_separate (h : Separates G) (x x' : Spin X) (s : Spin S) (y y' : Spin Y) :
    G.weight (pack x s y) * G.weight (pack x' s y') =
    G.weight (pack x s y') * G.weight (pack x' s y) := by
  unfold Graph.weight
  rw [mul_mul_mul_comm,mul_mul_mul_comm (∏ v, field (G.h v) (pack x s y' v))]
  simp only [← Finset.prod_mul_distrib]
  congr 1
  · exact Fintype.prod_congr _ _ fun v => field_separate _ v _ _ _ _ _
  · exact Fintype.prod_congr _ _ fun e => edge_separate _ (h e) _ _ _ _ _

def plus (X : Type*) : Spin X := fun _ => true

def model : Model (Spin S) (Spin X) (Spin Y) where
  l s x := G.weight (pack x s (plus Y))
  r s y := G.weight (pack (plus X) s y) / G.weight (pack (plus X) s (plus Y))
  lpos _ _ := G.weight_pos _
  rpos _ _ := div_pos (G.weight_pos _) (G.weight_pos _)

theorem factor (h : Separates G) (s : Spin S) (x : Spin X) (y : Spin Y) :
    G.weight (pack x s y) = (model G).l s x * (model G).r s y := by
  unfold model
  dsimp
  rw [← mul_div_assoc,eq_div_iff (G.weight_pos _).ne']
  exact weight_separate G h _ _ _ _ _

variable [DecidableEq X] [DecidableEq S] [DecidableEq Y]

omit [DecidableEq S] in
theorem row_eq (h : Separates G) (s : Spin S) (A : Test (Spin X)) (B : Test (Spin Y)) :
    (model G).row A B s = ∑ x, ∑ y, G.weight (pack x s y) * (A.val x * B.val y) := by
  unfold Model.row
  rw [Fintype.sum_mul_sum]
  apply Fintype.sum_congr
  intro x
  apply Fintype.sum_congr
  intro y
  rw [factor G h,mul_mul_mul_comm]

theorem sum_eq (h : Separates G) (A : Test (Spin X)) (B : Test (Spin Y)) :
    (model G).Z A B =
      ∑ a : Spin (Site X S Y), G.weight a *
        (A.val ((split X S Y a).2.1) * B.val ((split X S Y a).2.2)) := by
  rw [← Equiv.sum_comp (split X S Y).symm,Fintype.sum_prod_type]
  unfold Model.Z
  apply Fintype.sum_congr
  intro s
  rw [Fintype.sum_prod_type,row_eq G h]
  simp only [Equiv.apply_symm_apply]
  rfl

theorem base_eq (h : Separates G) :
    (model G).Z (all (Spin X)) (all (Spin Y)) = G.Z := by
  simp [sum_eq G h,all,Graph.Z]

theorem prob_eq (h : Separates G) (A : Test (Spin X)) (B : Test (Spin Y)) :
    (model G).prob A B =
      (∑ a : Spin (Site X S Y), G.weight a *
        (A.val ((split X S Y a).2.1) * B.val ((split X S Y a).2.2))) / G.Z := by
  rw [Model.prob,base_eq G h,sum_eq G h]

/-- The probability of a fixed patch spin pattern in the full spin law. -/
def marginal (x : Spin X) := (∑ a : Spin (Site X S Y),
  if (split X S Y a).2.1 = x then G.weight a else 0) / G.Z

theorem inner_eq (h : Separates G) : (model G).inner = marginal G := by
  funext x
  unfold Model.inner
  rw [prob_eq G h]
  simp [all,pin,marginal]

end Ising

/-! ## Simultaneous events in two separated regions -/

def tensor {X Y : Type*} (p : X → ℝ) (q : Y → ℝ) (t : X × Y) := p t.1 * q t.2

theorem tensor_law {X Y : Type*} [Fintype X] [Fintype Y]
    {p : X → ℝ} {q : Y → ℝ} (hp : Law p) (hq : Law q) : Law (tensor p q) := by
  refine ⟨fun t => mul_nonneg (hp.1 _) (hq.1 _),?_⟩
  unfold tensor
  rw [Fintype.sum_prod_type,← Fintype.sum_mul_sum,hp.2,hq.2,one_mul]

def pairResponse {X Y : Type*} (K : X → X → ℝ) (H : Y → Y → ℝ) (t u : X × Y) :=
  K t.1 u.1 * H t.2 u.2

theorem replica_tensor {X Y : Type*} [Fintype X] [Fintype Y]
    (p : X → ℝ) (q : Y → ℝ) (K : X → X → ℝ) (H : Y → Y → ℝ) :
    replica (tensor p q) (pairResponse K H) = replica p K * replica q H := by
  unfold replica
  rw [Fintype.sum_mul_sum,← Fintype.sum_prod_type
    (fun t : (X × X) × (Y × Y) =>
      K t.1.1 t.1.2 * (p t.1.1 * p t.1.2) * (H t.2.1 t.2.2 * (q t.2.1 * q t.2.2)))]
  apply Fintype.sum_equiv (Equiv.prodProdProdComm X Y X Y)
  rintro ⟨⟨x,y⟩,⟨x',y'⟩⟩
  change K x x' * H y y' * (p x * q y * (p x' * q y')) =
    K x x' * (p x * p x') * (H y y' * (q y * q y'))
  ring

namespace Model
variable {X Y : Type*} [Fintype X] [Fintype Y] [Nonempty S]
  [Nonempty X] [Nonempty Y] [DecidableEq X] [DecidableEq Y] (M : Model S X Y)

def joint (t : X × Y) := M.prob (pin t.1) (pin t.2)

theorem joint_law : Law M.joint := by
  refine ⟨fun t => (M.prob_pos _ _).le,?_⟩
  rw [Fintype.sum_prod_type]
  simp only [joint,prob,div_eq_mul_inv,← Finset.sum_mul,M.sum_right,M.sum_left]
  exact mul_inv_cancel₀ (M.Z_pos _ _).ne'

/-- Joint probability of the two local responses, against the actual joint law.
The right response may represent a whole family of earlier patch events. -/
theorem separated {δ : ℝ} (hz : 0 ≤ δ) (hδ : δ ≤ 1/4)
    (hm : ∀ x y, M.Mixing (pin x) (pin y) δ)
    {K : X → X → ℝ} {H : Y → Y → ℝ} (hk : ∀ x y, 0 ≤ K x y) (hh : ∀ x y, 0 ≤ H x y) :
    |replica M.joint (pairResponse K H) - replica M.inner K * replica M.outer H| ≤
      12*δ * (replica M.inner K * replica M.outer H) := by
  have he (t : X × Y) : |M.joint t - tensor M.inner M.outer t| ≤
      4*δ * tensor M.inner M.outer t := M.joint_error hδ (hm _ _)
  have hp := tensor_law M.inner_law M.outer_law
  have hf (t u : X × Y) : 0 ≤ pairResponse K H t u := mul_nonneg (hk _ _) (hh _ _)
  rw [← replica_tensor]
  refine (replica_error hp M.joint_law (by positivity) he hf).trans ?_
  apply mul_le_mul_of_nonneg_right _ (replica_nonneg hp hf)
  nlinarith [mul_nonneg hz (sub_nonneg.mpr hδ)]

end Model

/-- The accumulation of relative errors across fixed finite families,
including the case of zero probability. Here q n is the joint probability
of the first n events and p i the single-event marginal at step i. -/
theorem successive {p q : ℕ → ℝ} {ε : ℝ} (hε : 0 ≤ ε) (h₀ : q 0 = 1)
    (hp : ∀ i, 0 ≤ p i)
    (n : ℕ) (hs : ∀ i < n, |q (i+1) - q i * p i| ≤ ε * (q i * p i)) :
    |q n - ∏ i ∈ Finset.range n, p i| ≤
      ((1+ε)^n - 1) * ∏ i ∈ Finset.range n, p i := by
  induction n with
  | zero => simp [h₀]
  | succ n ih =>
    specialize ih (fun i hi => hs i (Nat.lt_succ_of_lt hi))
    let P := ∏ i ∈ Finset.range n, p i
    have hu : q n ≤ (1+ε)^n * P := by
      change |q n-P| ≤ ((1+ε)^n-1)*P at ih
      linarith only [(abs_le.mp ih).2]
    rw [Finset.prod_range_succ,pow_succ]
    change |q (n+1)-P*p n| ≤ _ * (P*p n)
    calc
      _ = |(q (n+1)-q n*p n) + (q n-P)*p n| := by congr 1; ring
      _ ≤ |q (n+1)-q n*p n| + |q n-P| * p n := by
        simpa [abs_mul,abs_of_nonneg (hp n)] using abs_add_le (q (n+1)-q n*p n) ((q n-P)*p n)
      _ ≤ ε * ((1+ε)^n*P*p n) + ((1+ε)^n-1)*P*p n := by
        apply add_le_add
        · exact (hs n (Nat.lt_succ_self _)).trans (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hu (hp n)) hε)
        · exact mul_le_mul_of_nonneg_right ih (hp n)
      _ = _ := by ring

theorem fixed_family {p q : ℕ → ℝ} {ε : ℝ} (hε : 0 ≤ ε) (h1 : ε ≤ 1)
    (h₀ : q 0 = 1) (hp : ∀ i, 0 ≤ p i)
    (n : ℕ) (hs : ∀ i < n, |q (i+1) - q i * p i| ≤ ε * (q i * p i)) :
    |q n - ∏ i ∈ Finset.range n, p i| ≤
      (2^n - 1) * ε * ∏ i ∈ Finset.range n, p i := by
  refine (successive hε h₀ hp n hs).trans ?_
  apply mul_le_mul_of_nonneg_right _ (Finset.prod_nonneg fun _ _ => hp _)
  clear hs
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,pow_succ]
    have hb := pow_le_pow_left₀ (show 0 ≤ 1+ε by linarith) (show 1+ε ≤ 2 by linarith) n
    nlinarith only [ih,mul_le_mul_of_nonneg_right hb hε]

/-! ## Arbitrary exterior weights, including hard pins -/

namespace Model

variable {X Y : Type*} [Fintype X] [Fintype Y] [Nonempty S]
  [Nonempty X] [Nonempty Y] [DecidableEq X] [DecidableEq Y] (M : Model S X Y)

omit [Nonempty S] [Nonempty X] [Nonempty Y] [DecidableEq X] in
theorem weight_right (A : Test X) (B : Test Y) :
    ∑ y, B.val y * M.Z A (pin y) = M.Z A B := by
  unfold Z
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Fintype.sum_congr
  intro s
  simp only [row,pin,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',
    Finset.mem_univ,↓reduceIte]
  rw [Finset.mul_sum]
  apply Fintype.sum_congr
  intro y
  ring

def exterior (B : Test Y) (y : Y) := B.val y * M.Z (all X) (pin y) / M.Z (all X) B

omit [Nonempty Y] [DecidableEq X] in
theorem exterior_law (B : Test Y) : Law (M.exterior B) := by
  refine ⟨fun y => div_nonneg (mul_nonneg (B.nonneg _) (M.Z_pos _ _).le) (M.Z_pos _ _).le,?_⟩
  simp only [exterior,div_eq_mul_inv,← Finset.sum_mul,M.weight_right]
  exact mul_inv_cancel₀ (M.Z_pos _ _).ne'

omit [Nonempty Y] [DecidableEq X] in
theorem given_mixture (A : Test X) (B : Test Y) :
    ∑ y, M.exterior B y * M.given A (pin y) = M.given A B := by
  have he (y : Y) : M.exterior B y * M.given A (pin y) =
      B.val y * M.Z A (pin y) / M.Z (all X) B := by
    have h := M.Z_pos (all X) (pin y)
    unfold exterior given
    field_simp
  simp_rw [he,div_eq_mul_inv,← Finset.sum_mul,weight_right]
  rfl

omit [DecidableEq X] in
theorem uniform_exterior (A : Test X) {δ : ℝ} (hδ : δ ≤ 1/4)
    (hm : ∀ y, M.Mixing A (pin y) δ) (B : Test Y) :
    |M.given A B - M.prob A (all Y)| ≤ 4*δ * M.prob A (all Y) := by
  rw [← M.given_mixture A B]
  exact mixture_error (M.exterior_law B) (fun y => M.conditional_error hδ (hm y))

def innerGiven (B : Test Y) (x : X) := M.given (pin x) B

omit [Nonempty Y] [DecidableEq Y] in
theorem innerGiven_law (B : Test Y) : Law (M.innerGiven B) := by
  refine ⟨fun x => (div_pos (M.Z_pos _ _) (M.Z_pos _ _)).le,?_⟩
  simp only [innerGiven,given,div_eq_mul_inv,← Finset.sum_mul,sum_left]
  exact mul_inv_cancel₀ (M.Z_pos _ _).ne'

theorem replica_given {δ : ℝ} (hz : 0 ≤ δ) (hδ : δ ≤ 1/4)
    (hm : ∀ x y, M.Mixing (pin x) (pin y) δ) (B : Test Y)
    {K : X → X → ℝ} (hk : ∀ x y, 0 ≤ K x y) :
    |replica (M.innerGiven B) K - replica M.inner K| ≤ 12*δ * replica M.inner K := by
  have he (x : X) : |M.innerGiven B x - M.inner x| ≤ 4*δ * M.inner x :=
    M.uniform_exterior (pin x) hδ (hm x) B
  refine (replica_error M.inner_law (M.innerGiven_law B) (by positivity) he hk).trans ?_
  apply mul_le_mul_of_nonneg_right _ (replica_nonneg M.inner_law hk)
  nlinarith [mul_nonneg hz (sub_nonneg.mpr hδ)]

end Model

namespace Ising
open scoped Classical

variable {X S Y E F : Type*}
  [Fintype X] [Fintype S] [Fintype Y] [Fintype E] [Fintype F]
  [DecidableEq X] [DecidableEq S] [DecidableEq Y] [DecidableEq F]
  (G : Graph (Site X S Y) E)

/-- The conditional probability of an event on the local disagreement
edges, using exactly the independent bond factors of the cover proof. -/
def response (P : Graph X F) (U : Mask F → Prop) (x y : Spin X) :=
  ∑ ω, if U ω then P.kernel (Graph.untwisted F) (x,y) ω else 0

omit [Fintype X] [DecidableEq X] in
theorem response_nonneg {P : Graph X F} (hk : ∀ e, 0 ≤ P.K e) (U : Mask F → Prop)
    (x y : Spin X) : 0 ≤ response P U x y := by
  apply Finset.sum_nonneg
  intro ω _
  split
  · exact P.kernel_nonneg hk _ _ _
  · exact le_rfl

omit [Fintype X] [DecidableEq X] in
theorem response_all (P : Graph X F) (x y : Spin X) :
    response P (fun _ => True) x y = 1 := by
  simp [response,Graph.kernel_sum]

/-- Patch projection of a Gibbs configuration. -/
def inside (a : Spin (Site X S Y)) := (split X S Y a).2.1
def outside (a : Spin (Site X S Y)) := (split X S Y a).2.2

/-- Full spin law reweighted by a possibly vanishing exterior potential.
A singleton indicator gives hard exterior pins. -/
def tilted (B : Test (Spin Y)) (a : Spin (Site X S Y)) :=
  G.weight a * B.val (outside a) /
    ∑ b : Spin (Site X S Y), G.weight b * B.val (outside b)

theorem project (h : Separates G) (B : Test (Spin Y)) (f : Spin X → ℝ) :
    (∑ x, (model G).innerGiven B x * f x) =
    ∑ a : Spin (Site X S Y), tilted G B a * f (inside a) := by
  simp only [Model.innerGiven,Model.given,sum_eq G h,all,one_mul,
    div_eq_mul_inv,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Fintype.sum_congr
  intro a
  simp [tilted,outside,inside,pin,div_eq_mul_inv,ite_mul,mul_ite]

/-- The local experiment samples two complete spin configurations,
then draws the bonds on the selected patch with the common local couplings. -/
def localEvent (B : Test (Spin Y)) (P : Graph X F) (U : Mask F → Prop) :=
  ∑ a : Spin (Site X S Y), ∑ b : Spin (Site X S Y),
    tilted G B a * (tilted G B b * response P U (inside a) (inside b))

theorem localEvent_eq (h : Separates G) (B : Test (Spin Y)) (P : Graph X F) (U : Mask F → Prop) :
    localEvent G B P U = replica ((model G).innerGiven B) (response P U) := by
  let m := (model G).innerGiven B
  have he : replica m (response P U) = ∑ x, m x * ∑ y, m y * response P U x y := by
    unfold replica
    rw [Fintype.sum_prod_type]
    simp_rw [Finset.mul_sum]
    apply Fintype.sum_congr
    intro x
    apply Fintype.sum_congr
    intro y
    ring
  rw [he,project G h B (fun x => ∑ y, m y * response P U x y)]
  unfold localEvent
  apply Fintype.sum_congr
  intro a
  rw [project G h B (response P U (inside a)),Finset.mul_sum]

theorem localEvent_bound (h : Separates G) {δ : ℝ} (hz : 0 ≤ δ) (hδ : δ ≤ 1/4)
    (hm : ∀ x y, (model G).Mixing (pin x) (pin y) δ)
    (B : Test (Spin Y)) {P : Graph X F} (hk : ∀ e, 0 ≤ P.K e) (U : Mask F → Prop) :
    |localEvent G B P U - localEvent G (all (Spin Y)) P U| ≤
      12*δ * localEvent G (all (Spin Y)) P U := by
  rw [localEvent_eq G h,localEvent_eq G h]
  exact (model G).replica_given hz hδ hm B (response_nonneg hk U)

end Ising

namespace Ising

variable {X S T Y E E' F : Type*}
  [Fintype X] [Fintype S] [Fintype T] [Fintype Y] [Fintype E] [Fintype E'] [Fintype F]
  [DecidableEq X] [DecidableEq S] [DecidableEq T] [DecidableEq Y] [DecidableEq F]
  (G : Graph (Site X S Y) E) (N : Graph (Site X T Y) E')

/-- The unnormalized joint weight of a patch pattern and a boundary pattern
is the sum of Boltzmann factors over all intervening spins. -/
theorem pinned_weight (h : Separates G) (x : Spin X) (y : Spin Y) :
    (model G).Z (pin x) (pin y) = ∑ s, G.weight (pack x s y) := by
  unfold Model.Z
  apply Fintype.sum_congr
  intro s
  rw [row_eq G h]
  simp [pin,mul_ite]

/-- Different graphs, possibly different shell state spaces. Proportionality
at fixed outer pins expresses a common interior specification. -/
theorem localEvent_compare (h : Separates G) (h' : Separates N) {δ : ℝ}
    (hz : 0 ≤ δ) (hδ : δ ≤ 1/4) (hm : ∀ x y, (model G).Mixing (pin x) (pin y) δ)
    (hc : ∀ y : Spin Y, ∃ k : ℝ, 0 < k ∧ ∀ x : Spin X,
      (∑ t, N.weight (pack x t y)) = k * ∑ s, G.weight (pack x s y))
    {P : Graph X F} (hk : ∀ e, 0 ≤ P.K e) (U : Mask F → Prop) :
    |localEvent N (all (Spin Y)) P U - localEvent G (all (Spin Y)) P U| ≤
      12*δ * localEvent G (all (Spin Y)) P U := by
  rw [localEvent_eq N h',localEvent_eq G h]
  refine Model.replica_comparison (model G) (model N) hz hδ hm ?_ (response_nonneg hk U)
  intro x y
  obtain ⟨k,hk',hs⟩ := hc y
  apply Model.common_conditional _ _ _ k hk'
  intro a
  rw [pinned_weight N h',pinned_weight G h]
  exact hs a

end Ising

/-! ## Optional reduction of shell TV to one-site influences

Here a joint coupling is an explicit input. The shell comparison above
needs only the resulting TV bounds and does not rely on its construction.
-/

namespace Coupling

variable {Ω X : Type*} [Fintype Ω] [Fintype X] [DecidableEq X]
def push (w : Ω → ℝ) (f : Ω → X) (x : X) := ∑ i, if f i = x then w i else 0

theorem push_law {w : Ω → ℝ} (hw : Law w) (f : Ω → X) : Law (push w f) := by
  constructor
  · intro x
    apply Finset.sum_nonneg
    intro i _
    split
    · exact hw.1 i
    · exact le_rfl
  · unfold push
    rw [Finset.sum_comm]
    simp [hw.2]

theorem push_TV {w : Ω → ℝ} (hw : Law w) (f g : Ω → X) :
    TV (push w f) (push w g) ≤ ∑ i, if f i = g i then 0 else w i := by
  let c := fun x i => if f i = g i then (if f i = x then w i else 0) else 0
  have hl (x : X) : ∑ i, c x i ≤ min (push w f x) (push w g x) := by
    apply le_min
    · apply Finset.sum_le_sum
      intro i _
      dsimp [c]
      split_ifs <;> first | exact le_rfl | exact hw.1 _
    · apply Finset.sum_le_sum
      intro i _
      by_cases h : f i = g i
      · simp [c,h]
      · dsimp [c]
        rw [ite_eq_right h]
        split
        · exact hw.1 i
        · exact le_rfl
  have h := Finset.sum_le_sum (s:=Finset.univ) fun x _ => hl x
  rw [overlap (push_law hw f) (push_law hw g),Finset.sum_comm] at h
  have ht : (∑ i, ∑ x, c x i) + (∑ i, if f i = g i then 0 else w i) = 1 := by
    rw [← Finset.sum_add_distrib,← hw.2]
    apply Fintype.sum_congr
    intro i
    by_cases he : f i = g i <;> simp [c,he]
  linarith only [ht,h]

private theorem spin_order {a b : Bool} (h : a ≤ b) : spin a ≤ spin b := by
  rw [Bool.le_iff_imp] at h
  cases a <;> cases b <;> simp [spin] at h ⊢

/-- An ordered grand coupling bounds shell TV by half the sum of the
extremal one-site mean spin differences. -/
theorem sandwich {w : Ω → ℝ} (hw : Law w) (l f g u : Ω → Spin X)
    (h₁ : ∀ i, l i ≤ f i) (h₂ : ∀ i, l i ≤ g i)
    (h₃ : ∀ i, f i ≤ u i) (h₄ : ∀ i, g i ≤ u i) :
    TV (push w f) (push w g) ≤
      ∑ x, ((∑ i, w i * spin (u i x)) - (∑ i, w i * spin (l i x))) / 2 := by
  have hl (i : Ω) (x : X) : 0 ≤ w i * ((spin (u i x) - spin (l i x)) / 2) := by
    exact mul_nonneg (hw.1 i) (div_nonneg (sub_nonneg.mpr
      (spin_order ((h₁ i x).trans (h₃ i x)))) (by norm_num))
  have hs (i : Ω) : (if f i = g i then 0 else w i) ≤
      ∑ x, w i * ((spin (u i x) - spin (l i x)) / 2) := by
    split
    · exact Finset.sum_nonneg fun x _ => hl i x
    next he =>
      obtain ⟨x,hx⟩ := Function.ne_iff.mp he
      have hne : l i x ≠ u i x := by
        intro h
        have ha := le_antisymm (h₃ i x) (h ▸ h₁ i x)
        have hb := le_antisymm (h₄ i x) (h ▸ h₂ i x)
        exact hx (ha.trans hb.symm)
      have hv : (spin (u i x) - spin (l i x)) / 2 = 1 := by
        have hu := Bool.le_iff_imp.mp ((h₁ i x).trans (h₃ i x))
        generalize l i x = a, u i x = b at hne hu ⊢
        cases a <;> cases b <;> simp [spin] at hne hu ⊢
      refine le_trans ?_ (Finset.single_le_sum (f:=fun t =>
        w i * ((spin (u i t) - spin (l i t)) / 2))
        (fun t _ => hl i t) (Finset.mem_univ x))
      rw [hv,mul_one]
  refine (push_TV hw f g).trans ((Finset.sum_le_sum fun i _ => hs i).trans_eq ?_)
  rw [Finset.sum_comm]
  apply Fintype.sum_congr
  intro x
  simp only [div_eq_mul_inv,← mul_assoc,mul_sub,← Finset.sum_mul,Finset.sum_sub_distrib]

end Coupling
end IsingBuffer

#print axioms IsingBuffer.overlap
#print axioms IsingBuffer.shell_bounds
#print axioms IsingBuffer.shell_relative
#print axioms IsingBuffer.Model.Z_pos
#print axioms IsingBuffer.Model.shell_law
#print axioms IsingBuffer.Model.shell_identity
#print axioms IsingBuffer.Model.conditional_ratio
#print axioms IsingBuffer.Model.joint_ratio
#print axioms IsingBuffer.Model.ratio_error
#print axioms IsingBuffer.Model.conditional_error
#print axioms IsingBuffer.Model.joint_error
#print axioms IsingBuffer.weighted_error
#print axioms IsingBuffer.mixture_error
#print axioms IsingBuffer.Model.mixture
#print axioms IsingBuffer.Model.change_boundary
#print axioms IsingBuffer.Model.common_conditional
#print axioms IsingBuffer.product_error
#print axioms IsingBuffer.replica_error
#print axioms IsingBuffer.Model.replica_comparison
#print axioms IsingBuffer.Ising.weight_separate
#print axioms IsingBuffer.Ising.factor
#print axioms IsingBuffer.Ising.row_eq
#print axioms IsingBuffer.Ising.sum_eq
#print axioms IsingBuffer.Ising.base_eq
#print axioms IsingBuffer.Ising.prob_eq
#print axioms IsingBuffer.Ising.inner_eq
#print axioms IsingBuffer.replica_tensor
#print axioms IsingBuffer.Model.joint_law
#print axioms IsingBuffer.Model.separated
#print axioms IsingBuffer.successive
#print axioms IsingBuffer.fixed_family
#print axioms IsingBuffer.Model.given_mixture
#print axioms IsingBuffer.Model.uniform_exterior
#print axioms IsingBuffer.Model.innerGiven_law
#print axioms IsingBuffer.Model.replica_given
#print axioms IsingBuffer.Ising.response_nonneg
#print axioms IsingBuffer.Ising.response_all
#print axioms IsingBuffer.Ising.project
#print axioms IsingBuffer.Ising.localEvent_eq
#print axioms IsingBuffer.Ising.localEvent_bound
#print axioms IsingBuffer.Ising.pinned_weight
#print axioms IsingBuffer.Ising.localEvent_compare
#print axioms IsingBuffer.Coupling.push_law
#print axioms IsingBuffer.Coupling.push_TV
#print axioms IsingBuffer.Coupling.sandwich
