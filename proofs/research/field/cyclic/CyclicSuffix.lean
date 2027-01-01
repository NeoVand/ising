import CyclicFew

/-! Derive the link tail and comparison to open-word weight directly from
positive suffix continuity with constants D and 2a. -/
noncomputable section
namespace IsingCyclic
open Real Finset
open scoped Classical
variable {M : ℕ} {X : Type} {D a : ℝ} {P : Profile M X}

structure Suffix (P : Profile M X) (D a : ℝ) : Prop where
  valid : Valid P
  pos : ∀ x i, 0 < P x i M
  amp : 0 ≤ D
  rate : 0 < a
  suffix : ∀ x i (j : Fin M), exp (-D * exp (-(2*a*j.val))) * P x i M ≤ P x i (j.val+1)

def enlarge (D a : ℝ) := (1+D)*exp (2*a)

theorem Valid.partialSum (H : Valid P) (x : X) (i k : Fin M) :
    ∑ j, (if j ≤ k then delta P x i j else 0) = P x i (k.val+1) := by
  rw [← sum_filter]
  have he : (∑ j ∈ univ.filter (fun j : Fin M => j ≤ k), delta P x i j) =
      ∑ j ∈ range (k.val+1), (P x i (j+1) - P x i j) := by
    refine sum_bij (fun j _ => j.val) (fun j hj => ?_) (fun _ _ _ _ h => Fin.ext h)
      (fun j hj => ?_) (fun _ _ => rfl)
    · have hj' := (mem_filter.mp hj).2
      exact mem_range.mpr (by omega)
    · have hj' := mem_range.mp hj
      exact ⟨⟨j,by omega⟩,mem_filter.mpr ⟨mem_univ _,by change j ≤ k.val;omega⟩, rfl⟩
  rw [he,sum_range_sub,H.1,sub_zero]

theorem Valid.cap (H : Valid P) (x : X) (i k : Fin M) :
    P x i (k.val+1) ≤ P x i M := by
  rw [← H.partialSum,← H.total]
  exact sum_le_sum fun j _ => by split <;> first | exact le_rfl | exact H.2 x i j

theorem enlarge_bound (hD : 0 ≤ D) (ha : 0 < a) : 1+D ≤ enlarge D a :=
  le_mul_of_one_le_right (by positivity) (one_le_exp_iff.mpr (by positivity))

theorem Suffix.tail (H : Suffix P D a) (x : X) :
    Tail (delta P x) (fun i => P x i M) (enlarge D a) a (exp (-a)) := by
  have hD := H.amp
  have ha := H.rate
  have he := enlarge_bound hD ha
  refine ⟨by linarith,ha,(exp_pos _).le,exp_lt_one_iff.mpr (by linarith),
    H.pos x,H.valid.2 x,H.valid.total x,?_,?_⟩
  · intro i j
    rw [H.valid.partialSum]
    apply le_trans _ (H.suffix x i j)
    apply mul_le_mul_of_nonneg_right _ (H.pos x i).le
    rw [neg_mul,neg_mul,← exp_nat_mul]
    apply exp_le_exp.mpr
    apply neg_le_neg
    exact mul_le_mul (by linarith) (exp_le_exp.mpr (by
      nlinarith [mul_nonneg ha.le (Nat.cast_nonneg (α := ℝ) j.val)])) (exp_pos _).le (by linarith)
  · intro i j
    have hpos := H.pos x i
    by_cases hj : j.val = 0
    · have h : delta P x i j ≤ P x i M := by
        unfold delta
        rw [show P x i j.val = 0 by rw [hj,H.valid.1],sub_zero]
        exact H.valid.cap x i j
      simp only [hj,Nat.cast_zero,mul_zero,exp_zero,mul_one,pow_zero]
      exact h.trans (le_mul_of_one_le_left hpos.le (by linarith))
    obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero hj
    have hprev : exp (-D * exp (-(2*a*(k:ℝ)))) * P x i M ≤ P x i j.val := by
      rw [hk]
      exact H.suffix x i ⟨k, by omega⟩
    have hlt : delta P x i j ≤ D*exp (-(2*a*(k:ℝ)))*P x i M := by
      have hx := mul_le_mul_of_nonneg_right (add_one_le_exp (-D * exp (-(2*a*(k:ℝ))))) hpos.le
      unfold delta
      linarith only [H.valid.cap x i j,hprev,hx]
    apply le_trans (mul_le_mul_of_nonneg_right hlt (exp_pos _).le)
    rw [hk,Nat.cast_succ,← exp_nat_mul]
    calc
      _ = D * exp (2*a) * exp (((k:ℝ)+1)* -a) * P x i M := by
        rw [mul_right_comm _ (P x i M),mul_assoc D,← exp_add,
          mul_assoc D (exp (2*a)),← exp_add]
        ring_nf
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ hpos.le
        rw [Nat.cast_succ,enlarge]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (by linarith : D ≤ 1+D) (exp_pos _).le) (exp_pos _).le

theorem Suffix.openBound (H : Suffix P D a) (x : X) :
    whole P x ≤ exp (scale (enlarge D a) (exp (-a))) * openWord P x := by
  let A := enlarge D a
  let r := exp (-a)
  have T := H.tail x
  have hh i : exp (-A*r^i.val)*P x i M ≤ P x i (i.val+1) := by
    rw [← H.valid.initial x i]
    exact T.lower i i
  have hn i : 0 ≤ P x i (i.val+1) := le_trans (mul_nonneg (exp_pos _).le (H.pos x i).le) (hh i)
  calc
    _ ≤ ∏ i, exp (A*r^i.val) * P x i (i.val+1) := by
      refine prod_le_prod₀ (fun i _ => (H.pos x i).le) (fun i _ => ?_)
      have h := mul_le_mul_of_nonneg_left (hh i) (exp_pos (A*r^i.val)).le
      rwa [← mul_assoc,← exp_add,neg_mul,add_neg_cancel,exp_zero,one_mul] at h
    _ ≤ _ := by
      rw [prod_mul_distrib,← exp_sum,← mul_sum,Fin.sum_univ_eq_sum_range (fun i => r^i)]
      exact mul_le_mul_of_nonneg_right
        (exp_le_exp.mpr (mul_le_mul_of_nonneg_left (geoBound T.hr T.hr' _) T.hD))
        (prod_nonneg fun i _ => hn i)

end IsingCyclic
#print axioms IsingCyclic.Valid.partialSum
#print axioms IsingCyclic.Valid.cap
#print axioms IsingCyclic.enlarge_bound
#print axioms IsingCyclic.Suffix.tail
#print axioms IsingCyclic.Suffix.openBound

