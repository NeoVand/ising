import ParityRing
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic.GCongr

/-! Finite-volume marked weights. A deleted spin is left free on the original spin set
with both values counted after all incident interactions and its field are removed. -/
noncomputable section
open IsingCover FieldParity Real Finset
open scoped Classical
namespace ConeMass

variable {V E : Type}

abbrev Mark (V E : Type) := Finset V × (E → State)

def site (h : ℝ) (s deleted : Bool) := if deleted then (1:ℝ) else field h s
def bond (k : ℝ) (s t deleted : Bool) := if deleted then (1:ℝ) else interaction k s t

def masked (G : Graph V E) (D : Finset V) (e : E) : Bool :=
  decide (G.src e ∈ D ∨ G.dst e ∈ D)

def SameOutside {ι α : Type} (s : Finset ι) (x y : ι → α) : Prop :=
  ∀ i, i ∉ s → x i = y i

def Local (G : Graph V E) (S : Finset V) (T : Finset E) (x y : Mark V E) : Prop :=
  (∀ v, v ∉ S → (v ∈ x.1 ↔ v ∈ y.1)) ∧ SameOutside T x.2 y.2 ∧
  ∀ e, e ∉ T → G.src e ∉ S ∧ G.dst e ∉ S

structure Constants (h k C : ℝ) : Prop where
  one : 1 ≤ C
  vertex : ∀ s a b, site h s a ≤ C * site h s b
  edge : ∀ s t a b, bond k s t a ≤ C * bond k s t b
  state : ∀ a b, c k a ≤ C * c k b

theorem constant_exists (h : ℝ) {k : ℝ} (hk : 0 < k) : ∃ C, Constants h k C := by
  have uniform {ι : Type} [Fintype ι] [Nonempty ι] (f : ι → ℝ)
      (hf : ∀ x, 0 < f x) : ∃ A, ∀ x y, f x ≤ A * f y := by
    let g := fun z : ι × ι => f z.1 / f z.2
    obtain ⟨z,_,hz⟩ := exists_max_image univ g univ_nonempty
    exact ⟨g z,fun x y => (div_le_iff₀ (hf y)).mp (hz (x,y) (mem_univ _))⟩
  have hv (s : Bool × Bool) : 0 < site h s.1 s.2 := by
    unfold site field
    split <;> positivity
  have he (s : Bool × Bool × Bool) : 0 < bond k s.1 s.2.1 s.2.2 := by
    unfold bond interaction
    split <;> positivity
  have hs (s : State) : 0 < c k s := by
    rcases s with _|(_|_)
    · exact zero_lt_one
    · exact sub_pos.mpr (one_lt_cosh.mpr (by positivity))
    · exact sinh_pos_iff.mpr (by positivity)
  obtain ⟨A,hA⟩ := uniform (fun s : Bool × Bool => site h s.1 s.2) hv
  obtain ⟨B,hB⟩ := uniform (fun s : Bool × Bool × Bool => bond k s.1 s.2.1 s.2.2) he
  obtain ⟨D,hD⟩ := uniform (c k) hs
  let C := max (max A B) (max D 1)
  have ha : A ≤ C := (le_max_left _ _).trans (le_max_left _ _)
  have hb : B ≤ C := (le_max_right _ _).trans (le_max_left _ _)
  have hd : D ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  exact ⟨C,(le_max_right _ _).trans (le_max_right _ _),
    fun s a b => (hA (s,a) (s,b)).trans (mul_le_mul_of_nonneg_right ha (hv (s,b)).le),
    fun s t a b => (hB (s,t,a) (s,t,b)).trans (mul_le_mul_of_nonneg_right hb (he (s,t,b)).le),
    fun a b => (hD a b).trans (mul_le_mul_of_nonneg_right hd (hs b).le)⟩

theorem prod_local {ι : Type} [Fintype ι] {f g : ι → ℝ} {C : ℝ} (S : Finset ι)
    (hp : ∀ i, 0 ≤ f i) (h : ∀ i, f i ≤ C * g i) (he : SameOutside S f g) :
    (∏ i, f i) ≤ C^S.card * ∏ i, g i := by
  classical
  have h₁ : (∏ i, if i ∈ S then C else 1) = C^S.card := by
    rw [←prod_filter,filter_mem_eq_inter,univ_inter,prod_const]
  rw [←h₁,←prod_mul_distrib]
  refine prod_le_prod₀ (fun i _ => hp i) fun i _ => ?_
  split
  · exact h _
  · rename_i hi
    rw [one_mul,he i hi]

variable [Fintype V] [DecidableEq V] [Fintype E] (G : Graph V E)

def zcut (D : Finset V) (s : Spin V) :=
  (∏ v, site (G.h v) (s v) (decide (v ∈ D))) *
    ∏ e, bond (G.K e) (s (G.src e)) (s (G.dst e)) (masked G D e)

def tau (D : Finset V) := (∑ s : Spin V, zcut G D s) / G.Z

def raw (x : Mark V E) := ∏ e, c (G.K e) (x.2 e)
def weight (x : Mark V E) := internal x.1.card (raw G x) * tau G x.1 ^ 2

theorem site_pos (h : ℝ) (a b : Bool) : 0 < site h a b := by
  unfold site field
  split <;> positivity

theorem bond_pos (k : ℝ) (a b d : Bool) : 0 < bond k a b d := by
  unfold bond interaction
  split <;> positivity

theorem zcut_pos (D : Finset V) (s : Spin V) : 0 < zcut G D s :=
  mul_pos (prod_pos fun _ _ => site_pos _ _ _) (prod_pos fun _ _ => bond_pos _ _ _ _)

theorem tau_nonneg (D : Finset V) : 0 ≤ tau G D :=
  div_nonneg (sum_nonneg fun _ _ => (zcut_pos G D _).le) G.Z_pos.le

omit [Fintype V] [DecidableEq V] in
theorem raw_nonneg (hk : ∀ e, 0 ≤ G.K e) (x : Mark V E) : 0 ≤ raw G x :=
  prod_nonneg fun e _ => c_nonneg (hk e) _

theorem weight_nonneg (hk : ∀ e, 0 ≤ G.K e) (x : Mark V E) : 0 ≤ weight G x := by
  have h := raw_nonneg G hk x
  unfold weight internal
  positivity

end ConeMass
#print axioms ConeMass.constant_exists
#print axioms ConeMass.prod_local
#print axioms ConeMass.tau_nonneg
#print axioms ConeMass.weight_nonneg
