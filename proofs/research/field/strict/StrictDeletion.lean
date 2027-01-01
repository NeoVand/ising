import StrictOscillation

/-! Along a deletion branch each visited vertex pays for its back edges.
The potential 3|R| - e(R) amortizes the total interaction cost exactly. -/
open Finset Spin Filter
noncomputable section
namespace DiagonalStrict
variable {T : Type} [DecidableEq T] (G : Net T) {u z : ℝ}

def pot (R : Finset T) := 3*R.card - edges G R

theorem pot_step {R : Finset T} {i : T} (hi : i ∉ R) :
    #(G.adj i ∩ R) + pot G (insert i R) = 3 + pot G R := by
  have h (S : Finset T) : edges G S ≤ 3*S.card := by
    have hx : (∑ j ∈ S, #(G.adj j ∩ S)) ≤ 6*S.card := by
      refine (sum_le_sum (g := fun _ => 6) (fun j _ =>
        (card_le_card inter_subset_left).trans (G.degree j))).trans ?_
      simp [Nat.mul_comm]
    unfold edges
    omega
  have ha := h (insert i R)
  have hb := h R
  unfold pot
  rw [edges_add _ _ _ hi,card_insert_of_notMem hi] at ha ⊢
  omega

theorem boost_bound {R B : Finset T} {i j : T} {f : T → ℝ}
    (hu : 0 < u) (hz : 0 < z) (hi : i ∉ R) (hB : B ⊆ G.adj i)
    (hf : f j ≤ z*(1+u)^#(G.adj j ∩ R)) :
    boost u f B j ≤ z*(1+u)^#(G.adj j ∩ insert i R) := by
  by_cases hj : j ∈ B
  · have hm := (G.symm _ _).mpr (hB hj)
    rw [boost,ite_eq_left hj,inter_insert_of_mem hm,
      card_insert_of_notMem (by simp [hi]),pow_succ,← mul_assoc]
    exact mul_le_mul_of_nonneg_right hf (by positivity)
  rw [boost,ite_eq_right hj,mul_one]
  exact hf.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (by linarith) (card_le_card
      (inter_subset_inter (Subset.refl _) (subset_insert _ _)))) hz.le)

theorem deletion (hu : 0 < u) (hz : 0 < z)
    (ht : z*u*(1+u)^12 ≤ 1/100) (o : T) (r : T → ℕ) (h0 : r o = 0)
    (hs : ∀ i j, j ∈ G.adj i → r i ≤ r j + 1)
    (k : ℕ) (i : T) (hi : k ≤ r i)
    (R s : Finset T) (hd : Disjoint s R)
    (f : T → ℝ) (hf : ∀ j, 0 < f j)
    (hc : ∀ j ∈ s, f j ≤ z*(1+u)^#(G.adj j ∩ R)) :
    msg G u f s i - msg G u f (s.erase o) i ≤
      (1+u)^pot G R * step u z ^ k := by
  have hx := step_pos hu hz
  induction k generalizing R s f i with
  | zero =>
    rw [pow_zero,mul_one]
    refine le_trans (b := 1) ?_ (one_le_pow₀ (by linarith))
    exact (sub_le_self _ (msg_bounds G hu.le hf _ i).1).trans (msg_bounds G hu.le hf s i).2
  | succ k ih =>
    by_cases hm : i ∈ s
    · have he : i ≠ o := by rintro rfl; omega
      have hR : i ∉ R := disjoint_left.mp hd hm
      have hd' : Disjoint (s.erase i) (insert i R) :=
        disjoint_insert_right.mpr ⟨notMem_erase _ _,hd.mono_left (erase_subset _ _)⟩
      let D := (1+u)^pot G (insert i R) * step u z ^ k
      have hD : 0 ≤ D := by unfold D; positivity
      refine le_trans (msg_osc G hu hf hm (mem_erase.mpr ⟨he,hm⟩) hD ?_) ?_
      · intro B hB j hj
        have hb := boost_pos hu.le hf B
        have hc' (a : T) (ha : a ∈ s.erase i) :
            boost u f B a ≤ z*(1+u)^#(G.adj a ∩ insert i R) :=
          boost_bound G hu hz hR hB (hc a (mem_of_mem_erase ha))
        have hs' (a : T) (ha : a ∈ s.erase i) : boost u f B a ≤ z*(1+u)^6 :=
          (hc' a ha).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith)
            ((card_le_card inter_subset_left).trans (G.degree a))) hz.le)
        rw [erase_right_comm]
        exact ⟨msg_small G hu hb hz ht hs' j,
          msg_small G hu hb hz ht (fun a ha => hs' a (mem_of_mem_erase ha)) j,
          ih j (by have := hs i j hj; omega) _ _ hd' _ hb hc'⟩
      · refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (hc i hm) (by norm_num : (0:ℝ) ≤ 7)) hu.le) hD).trans ?_
        unfold D
        rw [pow_succ (step u z) k]
        have ha := congrArg (fun n : ℕ => (1+u)^n) (pot_step G hR)
        rw [pow_add,pow_add] at ha
        exact le_of_eq (by
          linarith only [congrArg (fun q => 7*z*u*(step u z)^k*q) ha,
            congrArg (fun q => (1+u)^pot G R*(step u z)^k*q) (show step u z = 7*z*u*(1+u)^3 from rfl)])
    rw [absent G hm]
    exact (sub_nonpos.mpr (msg_bounds G hu.le hf _ i).1).trans (by positivity)

theorem vacant_cov (hu : 0 < u) (hz : 0 < z) (o i : T) (s : Finset T) :
    cov s (gas G u z) (single o) (single i) ≤
      msg G u (fun _ => z) s i - msg G u (fun _ => z) (s.erase o) i ∨
    cov s (gas G u z) (single o) (single i) ≤ 0 := by
  let W := gas G u z
  let f := fun _ : T => z
  have hf : ∀ j, 0 < f j := fun _ => hz
  have hw : weight G u f = W := by ext; simp [weight,W,gas,f]
  have hv : (1 - mean s W (single o)) * mean (s.erase o) W (single i) =
      mean s W (single i) - mean s W (single o * single i) := by
    have h := msg_vacant G hu.le hf s o
    rw [msg,hw] at h
    rw [h,mean,mean,mean,raw_vacant,← hw]
    change Z G u f (s.erase o) / Z G u f s * (_ / Z G u f (s.erase o)) =
      _ / Z G u f s - _ / Z G u f s
    have := Z_pos G hu.le hf (s.erase o)
    field_simp
  have hc : cov s W (single o) (single i) =
      (1 - mean s W (single o)) * (mean s W (single i) - mean (s.erase o) W (single i)) := by
    unfold cov
    linarith only [hv]
  have hb := msg_bounds G hu.le hf s o
  unfold msg at hb ⊢
  rw [hw] at hb ⊢
  change cov s W _ _ ≤ _ ∨ cov s W _ _ ≤ _
  rw [hc]
  rcases le_total 0 (mean s W (single i) - mean (s.erase o) W (single i)) with h|h
  · exact Or.inl (mul_le_of_le_one_left h (sub_le_self _ hb.1))
  exact Or.inr (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hb.2) h)

theorem improved_decay (hu : 0 < u) (hz : 0 < z)
    (ht : z*u*(1+u)^12 ≤ 1/100) (o : T) (r : T → ℕ) (h0 : r o = 0)
    (hs : ∀ i j, j ∈ G.adj i → r i ≤ r j + 1) (i : T) :
    bulkCov G u z o i ≤ step u z ^ r i := by
  apply le_of_tendsto (bulk_cov_limit G hu.le hz o i)
  filter_upwards with s
  rcases vacant_cov G hu hz o i s with h|h
  · exact h.trans (by simpa [pot,edges] using deletion G hu hz ht o r h0 hs (r i) i le_rfl ∅ s (by simp) (fun _ => z) (fun _ => hz) (by simp))
  exact h.trans (pow_nonneg (step_pos hu hz).le _)

end DiagonalStrict
#print axioms DiagonalStrict.pot_step
#print axioms DiagonalStrict.deletion
#print axioms DiagonalStrict.vacant_cov
#print axioms DiagonalStrict.improved_decay
