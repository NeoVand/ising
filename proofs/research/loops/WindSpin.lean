import CostMix

/-!
# A shell comparison directly on a finite graph

A partial exchange of two configurations proves the shell identity
without changing the vertex type. The upper bound uses only the TV
distance after reweighting on both sides of the separator.
-/
open Finset IsingCover IsingBuffer IsingCost
open scoped Classical
noncomputable section
namespace IsingWind

variable {V E : Type*}

def splice (L : V → Prop) (x y : Spin V) : Spin V := fun i => if L i then x i else y i

def swap (L : V → Prop) : Pair V ≃ Pair V where
  toFun t := (splice L t.1 t.2,splice L t.2 t.1)
  invFun t := (splice L t.1 t.2,splice L t.2 t.1)
  left_inv t := by ext v <;> by_cases h : L v <;> simp [splice,h]
  right_inv t := by ext v <;> by_cases h : L v <;> simp [splice,h]

def Depends (U : V → Prop) (A : Spin V → ℝ) :=
  ∀ x y, (∀ v, U v → x v = y v) → A x = A y

structure Separator (G : Graph V E) (U W L S : V → Prop) : Prop where
  left : ∀ i, U i → L i
  right : ∀ i, W i → ¬ L i
  edges : ∀ e, (L (G.src e) ↔ L (G.dst e)) ∨ S (G.src e) ∨ S (G.dst e)

def readOn (S : V → Prop) (x : Spin V) := splice S x (fun _ => false)

theorem read_eq {S : V → Prop} {x y : Spin V} (h : readOn S x = readOn S y)
    (v : V) (hv : S v) : x v = y v := by
  simpa [readOn,splice,hv] using congrFun h v

theorem read_swap {S L : V → Prop} {x y : Spin V} {s : Spin V} :
    (readOn S (splice L x y) = s ∧ readOn S (splice L y x) = s) ↔
      (readOn S x = s ∧ readOn S y = s) := by
  have he (a b : Spin V) (h : readOn S a = s) (k : readOn S b = s) :
      readOn S (splice L a b) = s := by
    ext i
    by_cases hi : L i
    · simpa [readOn,splice,hi] using congrFun h i
    · simpa [readOn,splice,hi] using congrFun k i
  constructor
  · rintro ⟨h,k⟩
    have hf (a b : Spin V) : splice L (splice L a b) (splice L b a) = a := by
      ext i; by_cases hi : L i <;> simp [splice,hi]
    exact ⟨by simpa [hf] using he _ _ h k,by simpa [hf] using he _ _ k h⟩
  exact fun h => ⟨he _ _ h.1 h.2,he _ _ h.2 h.1⟩

variable {G : Graph V E} {U W L S : V → Prop}
  [Fintype V] [Fintype E]

theorem Separator.weight (hs : Separator G U W L S) {x y : Spin V}
    (he : readOn S x = readOn S y) :
    G.weight x * G.weight y = G.weight (splice L x y) * G.weight (splice L y x) := by
  unfold Graph.weight
  rw [mul_mul_mul_comm,mul_mul_mul_comm (∏ v, field (G.h v) (splice L x y v))]
  simp only [← prod_mul_distrib]
  congr 1
  · apply Fintype.prod_congr
    intro i
    by_cases hi : L i <;> simp [splice,hi,mul_comm]
  apply Fintype.prod_congr
  intro e
  rcases hs.edges e with h|h|h
  · by_cases k : L (G.dst e) <;> simp [splice,h,k,mul_comm]
  · by_cases k : L (G.dst e) <;> simp [splice,read_eq he _ h,k,mul_comm]
  · by_cases k : L (G.src e) <;> simp [splice,read_eq he _ h,k,mul_comm]

variable [DecidableEq V]

def row (G : Graph V E) (S : V → Prop) (f : Spin V → ℝ) (s : Spin V) :=
  ∑ x, if readOn S x = s then G.weight x * f x else 0

def shell (G : Graph V E) (S : V → Prop) (f : Spin V → ℝ) (s : Spin V) :=
  row G S f s / G.moment f

def avg (G : Graph V E) (f : Spin V → ℝ) := G.moment f / G.Z

theorem pair_ite {A B : Prop} [Decidable A] [Decidable B] [Decidable (A ∧ B)] (x y : ℝ) :
    (if A then x else 0) * (if B then y else 0) = if A ∧ B then x*y else 0 := by
  by_cases h : A <;> by_cases k : B <;> simp [h,k]

theorem row_mul (hs : Separator G U W L S) {f g : Spin V → ℝ}
    (hf : Depends U f) (hg : Depends W g) (s : Spin V) :
    row G S f s * row G S g s = row G S (f*g) s * row G S 1 s := by
  unfold row
  rw [Fintype.sum_mul_sum,Fintype.sum_mul_sum,← Fintype.sum_prod_type',← Fintype.sum_prod_type']
  apply Fintype.sum_equiv (swap L)
  rintro ⟨x,y⟩
  simp only [pair_ite]
  simp only [swap,Equiv.coe_fn_mk,Pi.mul_apply,Pi.one_apply,mul_one,read_swap]
  by_cases hx : readOn S x = s ∧ readOn S y = s
  · rw [ite_eq_left hx,ite_eq_left hx]
    have hf' : f (splice L x y) = f x := hf _ _ fun v h => by simp [splice,hs.left v h]
    have hg' : g (splice L x y) = g y := hg _ _ fun v h => by simp [splice,hs.right v h]
    rw [hf',hg',mul_mul_mul_comm,hs.weight (hx.1.trans hx.2.symm)]
    ring
  rw [ite_eq_right hx,ite_eq_right hx]

theorem moment_nonneg {f : Spin V → ℝ} (hf : ∀ x, 0 ≤ f x) (G : Graph V E) :
    0 ≤ G.moment f :=
  sum_nonneg fun x _ => mul_nonneg (G.weight_pos _).le (hf x)

theorem avg_nonneg {f : Spin V → ℝ} (hf : ∀ x, 0 ≤ f x) (G : Graph V E) :
    0 ≤ avg G f := div_nonneg (moment_nonneg hf G) G.Z_pos.le

theorem shell_law {f : Spin V → ℝ} (hf : ∀ x, 0 ≤ f x) (hp : 0 < G.moment f) :
    Law (shell G S f) := by
  constructor
  · intro s
    apply div_nonneg _ hp.le
    apply sum_nonneg
    intro x _
    split
    · exact mul_nonneg (G.weight_pos _).le (hf x)
    exact le_rfl
  unfold shell row
  rw [← Finset.sum_div,sum_comm]
  simp
  exact div_self hp.ne'

theorem moment_one (G : Graph V E) : G.moment 1 = G.Z := by simp [Graph.moment,Graph.Z]



def SpinBound (G : Graph V E) (U W : V → Prop) :=
  ∀ f g : Spin V → ℝ, Depends U f → Depends W g → (∀ x, 0 ≤ f x) → (∀ x, 0 ≤ g x) →
    avg G (f*g) ≤ (4/3) * avg G f * avg G g

/-- Only TV under joint conditioning is needed for an upper estimate. -/
theorem shell_upper (hs : Separator G U W L S)
    (ht : ∀ f : Spin V → ℝ, Depends (fun v => U v ∨ W v) f →
      (∀ x, 0 ≤ f x) → 0 < G.moment f →
      TV (shell G S 1) (shell G S f) ≤ 1/12) :
    SpinBound G U W := by
  intro f g hf hg h₁ h₂
  have hp := G.Z_pos
  by_cases hfg : 0 < G.moment (f*g)
  · have hpos (k : Spin V → ℝ) (hk : ∀ x, 0 ≤ k x) (hx : ∃ x, k x ≠ 0) :
        0 < G.moment k := by
      obtain ⟨x,hx⟩ := hx
      exact sum_pos' (fun i _ => mul_nonneg (G.weight_pos i).le (hk i))
        ⟨x,mem_univ _,mul_pos (G.weight_pos _) (lt_of_le_of_ne (hk _) (Ne.symm hx))⟩
    have hnull : G.moment 0 = 0 := by simp [Graph.moment]
    have h₃ := hpos f h₁ (by by_contra! hn; rw [show f = 0 from funext hn,zero_mul,hnull] at hfg; exact lt_irrefl _ hfg)
    have h₄ := hpos g h₂ (by by_contra! hn; rw [show g = 0 from funext hn,mul_zero,hnull] at hfg; exact lt_irrefl _ hfg)
    have h₅ : ∀ x, 0 ≤ (f*g) x := fun x => mul_nonneg (h₁ x) (h₂ x)
    have htv := ht (f*g) (by
      intro x y he
      rw [Pi.mul_apply,Pi.mul_apply,hf x y (fun i hi => he i (.inl hi)),hg x y (fun i hi => he i (.inr hi))]) h₅ hfg
    let r := (G.moment (f*g) * G.Z) / (G.moment f * G.moment g)
    have hr : 0 < r := by unfold r; positivity
    have he (s : Spin V) : shell G S f s * shell G S g s =
        r * shell G S 1 s * shell G S (f*g) s := by
      unfold shell r
      rw [moment_one]
      field_simp
      rw [row_mul hs hf hg]
      ring
    have hh := (shell_bounds (shell_law (S:=S) (f:=1) (fun _ => zero_le_one) (by rw [moment_one]; exact hp))
      (shell_law h₁ h₃) (shell_law h₂ h₄) (shell_law h₅ hfg) hr.le he).2
    have hh' : Real.sqrt r * (11/12) ≤ 1 :=
      (mul_le_mul_of_nonneg_left (by linarith) (Real.sqrt_nonneg r)).trans hh
    have hu : r ≤ 4/3 := by
      nlinarith [Real.sq_sqrt hr.le,Real.sqrt_nonneg r]
    unfold avg
    have hu' := (div_le_iff₀ (mul_pos h₃ h₄)).mp hu
    field_simp
    linarith
  exact (div_nonpos_of_nonpos_of_nonneg (le_of_not_gt hfg) hp.le).trans
    (mul_nonneg (mul_nonneg (by norm_num) (avg_nonneg h₁ G)) (avg_nonneg h₂ G))

end IsingWind

#print axioms IsingWind.read_swap
#print axioms IsingWind.Separator.weight
#print axioms IsingWind.row_mul
#print axioms IsingWind.shell_law
#print axioms IsingWind.shell_upper
