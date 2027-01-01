import ConeFKG
import ConeTails

/-! Sharp multi-port crossing control. The price is a sum over endpoint
pairs. No field-dependent replacement of the physical axial rate. -/
noncomputable section
open Finset IsingCover FieldParity
open scoped Classical
namespace ConeMass
variable {V E : Type} {A B : Finset V} {s t : Spin V}
def atom (v : V) (s : Spin V) := spin (s v)
def linear (A : Finset V) := ∑ v ∈ A, atom v
def lifted (A : Finset V) := (fun _ : Spin V => (A.card:ℝ)+1) + linear A

theorem mono_atom {x y : Bool} (h : x ≤ y) : spin x ≤ spin y := by
  cases x <;> cases y <;> simp [spin] at h ⊢
  exact ((by decide : ¬ true ≤ false) h).elim

theorem mono_product (A : Finset V) (s : Spin V) :
    -1 ≤ monomial A s ∧ monomial A s ≤ 1 := by
  apply abs_le.mp
  rw [monomial,abs_prod]
  exact (prod_eq_one (fun v _ => by cases s v <;> norm_num [spin])).le

theorem lifted_pos (A : Finset V) (s : Spin V) : 1 ≤ lifted A s := by
  have h : ∑ _ ∈ A, (-1:ℝ) ≤ linear A s := by
    rw [linear,Finset.sum_apply]
    exact sum_le_sum (fun v _ => by cases h : s v <;> simp [atom,h,spin])
  rw [sum_const,nsmul_eq_mul] at h
  simp only [lifted,Pi.add_apply]
  linarith

theorem linear_change (A : Finset V) (h : s ≤ t) :
    |monomial A t - monomial A s| ≤ lifted A t - lifted A s := by
  have h₀ (v) (_ : v ∈ A) : 0 ≤ atom v t - atom v s := sub_nonneg.mpr (mono_atom (h v))
  simp only [lifted,Pi.add_apply,add_sub_add_left_eq_sub,linear,Finset.sum_apply,←sum_sub_distrib]
  by_cases he : ∀ v ∈ A, s v = t v
  · have hm : monomial A t = monomial A s := prod_congr rfl fun v hv => congrArg spin (he _ hv).symm
    rw [hm,sub_self,abs_zero]
    exact sum_nonneg h₀
  push Not at he
  obtain ⟨v,hv,he⟩ := he
  have hl : atom v t - atom v s = 2 := by
    have hs := h v
    unfold atom
    revert he hs
    cases s v <;> cases t v <;> norm_num [spin]
  apply le_trans _ (single_le_sum h₀ hv)
  rw [hl,abs_le]
  constructor <;> linarith [mono_product A t,mono_product A s]

theorem increasing (A : Finset V) :
    (0 ≤ lifted A + monomial A ∧ Monotone (lifted A + monomial A)) ∧
    (0 ≤ lifted A - monomial A ∧ Monotone (lifted A - monomial A)) := by
  constructor
  · constructor
    · intro s
      change 0 ≤ lifted A s + monomial A s
      linarith [lifted_pos A s,mono_product A s]
    intro s t h
    simp only [Pi.add_apply]
    linarith [(abs_le.mp (linear_change A h)).1]
  constructor
  · intro s
    change 0 ≤ lifted A s - monomial A s
    linarith [lifted_pos A s,mono_product A s]
  intro s t h
  simp only [Pi.sub_apply]
  linarith [(abs_le.mp (linear_change A h)).2]

variable [Fintype V] [Fintype E] (G : Graph V E)

theorem newman (hk : ∀ e, 0 ≤ G.K e) (A B : Finset V) :
    bil G (monomial A) (monomial B) ≤ bil G (linear A) (linear B) := by
  obtain ⟨⟨h₁,h₂⟩,h₃,h₄⟩ := increasing A
  obtain ⟨⟨g₁,g₂⟩,g₃,g₄⟩ := increasing B
  have ha := bil_nonneg G hk h₁ g₃ h₂ g₄
  have hb := bil_nonneg G hk h₃ g₁ h₄ g₂
  rw [bil_add,bil_symm G (lifted A),bil_sub,bil_symm G (monomial A),bil_sub] at ha
  rw [bil_sub,bil_symm G (lifted A),bil_add,bil_symm G (monomial A),bil_add] at hb
  have he : bil G (lifted B) (lifted A) = bil G (linear A) (linear B) := by
    rw [lifted,lifted,bil_add,bil_const,zero_add,bil_symm,bil_add,bil_const,zero_add]
  rw [bil_symm G (monomial A)]
  linarith

theorem bil_atom (u v : V) : bil G (atom u) (atom v) / G.Z^2 = G.covariance u v := by
  unfold bil atom Graph.covariance Graph.mean Graph.moment
  have h := G.Z_pos
  field_simp

theorem bil_linear (A B : Finset V) :
    bil G (linear A) (linear B) / G.Z^2 = ∑ u ∈ A, ∑ v ∈ B, G.covariance u v := by
  unfold linear
  rw [bil_sum,div_eq_mul_inv,sum_mul]
  apply sum_congr rfl
  intro u _
  rw [bil_symm,bil_sum,sum_mul]
  apply sum_congr rfl
  intro v _
  rw [bil_symm,←div_eq_mul_inv,bil_atom]

theorem multi (hk : ∀ e, 0 ≤ G.K e) (hh : ∀ v, 0 ≤ G.h v)
    (hd : Disjoint A B) (hb : Odd B.card) :
    Chart.total G (A ∪ B) ≤ ∑ u ∈ A, ∑ v ∈ B, G.covariance u v := by
  apply le_trans (several G hk hh A B hd hb)
  rw [←bil_linear]
  refine le_trans ?_ (div_le_div_of_nonneg_right (newman G hk A B) (sq_nonneg _))
  have he : spinJoint G A B = ∑ s, G.weight s * (monomial A s * monomial B s) := by
    simp only [spinJoint,mul_assoc]
  rw [he,bil,spinSum,spinSum]
  have hz := G.Z_pos
  apply le_of_eq
  field_simp

end ConeMass
#print axioms ConeMass.newman
#print axioms ConeMass.multi
