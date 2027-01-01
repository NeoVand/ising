import ConeGeometry
import ConeEnergy
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Finset.Powerset

/-! A selection of b centers has at least q^b possibilities when qb
centers are available. Each inverse image comes with a local code,
whose volume is bounded in terms of the affected vertices and bonds. -/
noncomputable section
open Finset Real IsingCover FieldParity
open scoped Classical
namespace ConeMass

theorem choose_lower {q n b : ℕ} (hq : 1 ≤ q) (hn : q*b ≤ n) :
    q^b ≤ n.choose b := by
  induction b generalizing n with
  | zero => simp
  | succ b ih =>
    cases n with
    | zero => exact ((Nat.mul_pos hq (Nat.succ_pos b)).not_ge hn).elim
    | succ n =>
      have hu : q*b ≤ n := by rw [Nat.mul_succ] at hn; omega
      apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos b)
      rw [←Nat.add_one_mul_choose_eq,pow_succ,mul_assoc,mul_comm (q^b)]
      exact Nat.mul_le_mul hn (ih hu)

variable {V E : Type} {X : Type} [DecidableEq V]

def code (S : Finset V) (T : Finset E) (x : Mark V E) :
    (↥S → Bool) × (↥T → State) :=
  (fun v => decide (v.val ∈ x.1),fun e => x.2 e.val)

theorem count_preimages {G : Graph V E} {U : Finset (Mark V E)}
    {S : Finset V} {T : Finset E} {y : Mark V E}
    (hl : ∀ x ∈ U, Local G S T x y) : U.card ≤ 3^(S.card+T.card) := by
  have hi : Set.InjOn (code S T) U := by
    intro u hu v hv he
    refine Prod.ext ?_ ?_
    · ext i
      by_cases h : i ∈ S
      · have h₀ := congrFun (congrArg Prod.fst he) (⟨i,h⟩ : ↥S)
        simpa only [code,decide_eq_decide] using h₀
      exact ((hl u hu).1 i h).trans ((hl v hv).1 i h).symm
    · funext i
      by_cases h : i ∈ T
      · exact congrFun (congrArg Prod.snd he) (⟨i,h⟩ : ↥T)
      exact ((hl u hu).2.1 i h).trans ((hl v hv).2.1 i h).symm
  rw [←card_image_of_injOn hi]
  refine (card_le_univ _).trans ?_
  simp only [Fintype.card_prod,Fintype.card_fun,Fintype.card_coe,
    State,Fintype.card_option,Fintype.card_bool,pow_add]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left (by decide) _) le_rfl

omit [DecidableEq V] in
theorem many_images [Fintype V] (U W : Finset X) (f : X → ℝ) (pos : ∀ x, 0 ≤ f x)
    (good cp : X → Finset V) (F : X → X → Finset V → Prop)
    {q b : ℕ} (hq : 1 ≤ q) {C : ℝ} (hc : 0 ≤ C)
    (hg : ∀ x ∈ U, q*b ≤ (good x).card)
    (cover : ∀ x ∈ U, ∀ A ∈ (good x).powersetCard b, ∃ y ∈ W, F x y A)
    (back : ∀ x ∈ U, ∀ y ∈ W, ∀ A, F x y A → A ⊆ cp y ∧ (cp y).card ≤ 4*b)
    (fib : ∀ y ∈ W, ∀ A : Finset V, A.card = b →
      (∑ x ∈ U with F x y A, f x) ≤ C^b*f y) :
    (q:ℝ)^b * ∑ x ∈ U, f x ≤ (16*C)^b * ∑ y ∈ W, f y := by
  let sets := (univ : Finset V).powersetCard b
  let w := fun x y A => if F x y A then f x else 0
  have nonneg (x y A) : 0 ≤ w x y A := by unfold w; split; exact pos x; exact le_rfl
  have low (x) (hx : x ∈ U) :
      (q:ℝ)^b * f x ≤ ∑ y ∈ W, ∑ A ∈ sets, w x y A := by
    rw [sum_comm]
    have hb : (good x).powersetCard b ⊆ sets := powersetCard_mono (subset_univ _)
    have hi : (q:ℝ)^b ≤ ((good x).powersetCard b).card := by
      rw [card_powersetCard]
      exact_mod_cast choose_lower hq (hg x hx)
    refine (mul_le_mul_of_nonneg_right hi (pos x)).trans ?_
    rw [←nsmul_eq_mul,←sum_const]
    refine le_trans (sum_le_sum ?_) (sum_le_sum_of_subset_of_nonneg hb
      (fun A _ _ => sum_nonneg fun y _ => nonneg x y A))
    intro A hA
    obtain ⟨y,hy,he⟩ := cover x hx A hA
    exact (le_of_eq (by simp [w,he] : f x = w x y A)).trans
      (single_le_sum (f:=fun y => w x y A) (fun _ _ => nonneg _ _ _) hy)
  have high (y) (hy : y ∈ W) :
      (∑ A ∈ sets, ∑ x ∈ U, w x y A) ≤ (16*C)^b*f y := by
    let B := sets.filter fun A => ∃ x ∈ U, F x y A
    have hcard : B.card ≤ 16^b := by
      by_cases he : B.Nonempty
      · obtain ⟨A,ha⟩ := he
        obtain ⟨x,hx,h₀⟩ := (mem_filter.mp ha).2
        have hsub : B ⊆ (cp y).powerset := by
          intro A hA
          obtain ⟨z,hz,h₁⟩ := (mem_filter.mp hA).2
          exact mem_powerset.mpr (back z hz y hy A h₁).1
        refine (card_le_card hsub).trans ?_
        rw [card_powerset,show (16:ℕ)^b = 2^(4*b) by rw [pow_mul]; rfl]
        exact Nat.pow_le_pow_right (by decide) (back x hx y hy A h₀).2
      simp [not_nonempty_iff_eq_empty.mp he]
    have he : ∑ A ∈ B, ∑ x ∈ U, w x y A = ∑ A ∈ sets, ∑ x ∈ U, w x y A := by
      apply sum_subset (filter_subset _ _)
      intro A hA ha
      apply sum_eq_zero
      intro x hx
      exact ite_eq_right (fun he => ha (mem_filter.mpr ⟨hA,x,hx,he⟩))
    rw [←he]
    refine (sum_le_sum (g:=fun _ => C^b*f y) ?_).trans ?_
    · intro A hA
      have ht := fib y hy A (mem_powersetCard.mp (mem_filter.mp hA).1).2
      rw [sum_filter] at ht
      exact ht
    rw [sum_const,nsmul_eq_mul,mul_pow,mul_assoc]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard)
      (mul_nonneg (pow_nonneg hc _) (pos _))
  rw [mul_sum,mul_sum]
  refine (sum_le_sum low).trans ?_
  rw [sum_comm]
  exact sum_le_sum fun y hy => by rw [sum_comm]; exact high y hy

end ConeMass
#print axioms ConeMass.choose_lower
#print axioms ConeMass.count_preimages
#print axioms ConeMass.many_images
