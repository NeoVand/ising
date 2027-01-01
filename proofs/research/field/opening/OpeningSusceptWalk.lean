import OpeningSusceptRow

/-! The restored bond is still absent for the neighboring correlation.
Thus after the first step at most five choices remain in degree six.
The induction uses finite graphs with arbitrary subsets of bonds. -/
noncomputable section
namespace FieldParity.Local.Suscept
open IsingCover IsingCover.Graph Finset Real
open scoped Classical
variable {V E : Type*} [DecidableEq V] [DecidableEq E] (G : Graph V E) {S : Finset E} {u : V} {e : E}

omit [DecidableEq E] in
theorem fan_other (he : e ∈ fan G S u) :
    ∃ v, joins G e u v ∧ e ∈ fan G S v := by
  obtain ⟨hS,hk,hx|hx⟩ := mem_filter.mp he
  · exact ⟨G.dst e,Or.inl ⟨hx,rfl⟩,mem_filter.mpr ⟨hS,hk,Or.inr rfl⟩⟩
  exact ⟨G.src e,Or.inr ⟨rfl,hx⟩,mem_filter.mpr ⟨hS,hk,Or.inl rfl⟩⟩

theorem fan_erase (he : e ∈ fan G S u) :
    ((fan G (S.erase e) u).card : ℝ)+1 = (fan G S u).card := by
  have hf : fan G (S.erase e) u = (fan G S u).erase e := by
    ext i
    simp [fan,and_assoc]
  rw [hf]
  exact_mod_cast card_erase_add_one he

variable [Fintype V] [Fintype E]
variable {κ a r : ℝ} {w : V → ℝ}

theorem row_bound (hK : ∀ e, G.K e ≠ 0 → G.K e = κ) (hk : 0 ≤ κ)
    (hh : ∀ i, G.h i = 0) (hD : ∀ v, (fan G univ v).card ≤ 6)
    (hw : ∀ y, 0 ≤ w y)
    (hstep : ∀ e, G.K e ≠ 0 → ∀ x y, joins G e x y → w y ≤ a*w x)
    (hr : 0 ≤ r) (heq : tanh κ * a * (1+5*r) = r)
    (S : Finset E) (u : V) :
    row G S w u ≤ w u + (fan G S u).card * (r*w u) := by
  have hn (i) : 0 ≤ G.K i := by
    by_cases hi : G.K i = 0
    · exact hi.ge
    rwa [hK i hi]
  induction S using Finset.strongInductionOn generalizing u with
  | _ S ih =>
    rcases (fan G S u).eq_empty_or_nonempty with hem|⟨e,he⟩
    · rw [isolated G hh hem,hem]
      simp
    obtain ⟨v,hj,hv⟩ := fan_other G he
    have hs := (mem_filter.mp he).1
    have hne := (mem_filter.mp he).2.1
    have hp := ih (S.erase e) (erase_ssubset hs)
    have h₁ : (fan G S v).card ≤ 6 :=
      (card_le_card (show fan G S v ⊆ fan G univ v from
        fun i hi => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hi).2⟩)).trans (hD v)
    have h₂ : ((fan G (S.erase e) v).card:ℝ) ≤ 5 := by
      have hd : ((fan G S v).card:ℝ) ≤ 6 := by exact_mod_cast h₁
      linarith only [hd,fan_erase G hv]
    have hub : row G (S.erase e) w v ≤ (1+5*r)*(a*w u) := by
      calc
        _ ≤ _ := hp v
        _ ≤ w v + 5*(r*w v) := add_le_add le_rfl
          (mul_le_mul_of_nonneg_right h₂ (mul_nonneg hr (hw v)))
        _ = (1+5*r)*w v := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (hstep e hne _ _ hj) (by positivity)
    have ht := row_step G hn (fun i => (hh i).ge) (notMem_erase e S) hj hw
    rw [insert_erase hs,hK e hne] at ht
    apply (ht.trans (add_le_add (hp u) (mul_le_mul_of_nonneg_left hub (tanh_nn hk)))).trans
    rw [← fan_erase G he]
    exact le_of_eq (by linear_combination w u * heq)

def tail (κ a : ℝ) := tanh κ * a / (1-5*tanh κ*a)

theorem full_row (hK : ∀ e, G.K e ≠ 0 → G.K e = κ) (hk : 0 ≤ κ)
    (hh : ∀ i, G.h i = 0) (hD : ∀ v, (fan G univ v).card ≤ 6)
    (hw : ∀ y, 0 ≤ w y) (ha : 0 ≤ a)
    (hstep : ∀ e, G.K e ≠ 0 → ∀ x y, joins G e x y → w y ≤ a*w x)
    (hs : 5*tanh κ*a < 1) (u : V) :
    (∑ y, w y * avg G (pair u y)) ≤ w u + 6 * (tail κ a*w u) := by
  have hr : 0 ≤ tail κ a :=
    div_nonneg (mul_nonneg (tanh_nn hk) ha) (sub_nonneg.mpr hs.le)
  have he : tanh κ * a * (1+5*tail κ a) = tail κ a := by
    have hn : 0 < 1-5*tanh κ*a := sub_pos.mpr hs
    have hm : tail κ a * (1-5*tanh κ*a) = tanh κ*a := div_mul_cancel₀ _ hn.ne'
    linear_combination -hm
  have hu := row_bound G hK hk hh hD hw hstep hr he univ u
  rw [row,all_on] at hu
  exact hu.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (by exact_mod_cast hD u) (mul_nonneg hr (hw u))))

end FieldParity.Local.Suscept
#print axioms FieldParity.Local.Suscept.fan_other
#print axioms FieldParity.Local.Suscept.fan_erase
#print axioms FieldParity.Local.Suscept.row_bound
#print axioms FieldParity.Local.Suscept.full_row
