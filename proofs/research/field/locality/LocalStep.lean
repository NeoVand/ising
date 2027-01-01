import LocalMix
noncomputable section
namespace FieldParity.Local
open IsingCover IsingCover.Graph Finset Real
open scoped Classical
variable {V E : Type*} (G : Graph V E) (a : Config V E)

variable [DecidableEq V] [DecidableEq E]

def onSet (S : Finset E) : Graph V E :=
  {G with K := fun e => if e ∈ S then G.K e else 0}

def foot (e : E) : Finset V :=
  if G.src e = G.dst e then ∅ else {G.src e,G.dst e}

omit [DecidableEq E] in
theorem foot_eval (e : E) (s : Spin V) :
    monomial (foot G e) s = spin (s (G.src e)) * spin (s (G.dst e)) := by
  by_cases he : G.src e = G.dst e
  · simp [foot,he,monomial]
    cases s (G.dst e) <;> norm_num [spin]
  · simp [foot,he,monomial]

omit [DecidableEq E] in
theorem bond_exact (e : E) (s : Spin V) :
    interaction (G.K e) (s (G.src e)) (s (G.dst e)) =
      cosh (G.K e) + sinh (G.K e) * monomial (foot G e) s := by
  rw [foot_eval]
  cases s (G.src e) <;> cases s (G.dst e) <;> simp [interaction,spin,cosh_eq,sinh_eq] <;> ring

omit [DecidableEq V] in
theorem onK (hK : ∀ i, 0 ≤ G.K i) (S : Finset E) (i : E) :
    0 ≤ (onSet G S).K i := by simp [onSet]; split <;> simp [hK i]

omit [DecidableEq V] in
theorem all_on [Fintype E] : onSet G univ = G := by simp [onSet]

variable [Fintype V] [Fintype E] {S : Finset E} {e : E}

theorem weight_insert (he : e ∉ S) (s : Spin V) :
    (onSet G (insert e S)).weight s = (onSet G S).weight s *
      (cosh (G.K e) + sinh (G.K e) * monomial (foot G e) s) := by
  have hw (T : Finset E) :
      (onSet G T).weight s = (∏ v, field (G.h v) (s v)) *
      ∏ i ∈ T, interaction (G.K i) (s (G.src i)) (s (G.dst i)) := by
    unfold weight
    congr 1
    rw [← prod_subset (subset_univ T)]
    · exact prod_congr rfl fun i hi => by simp [onSet,hi]
    · exact fun i _ hi => by simp [onSet,hi,interaction]
  rw [hw,hw,prod_insert he,bond_exact]
  ring

theorem sum_insert (he : e ∉ S) (A : Finset V) :
    spinSum (onSet G (insert e S)) A = cosh (G.K e) * spinSum (onSet G S) A +
      sinh (G.K e) * spinJoint (onSet G S) A (foot G e) := by
  unfold spinSum spinJoint
  rw [mul_sum,mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro s _
  rw [weight_insert G he]
  ring

def gain (S : Finset E) (e : E) :=
  cosh (G.K e) + sinh (G.K e) * avg (onSet G S) (foot G e)

theorem Z_insert (he : e ∉ S) :
    (onSet G (insert e S)).Z = (onSet G S).Z * gain G S e := by
  have hw := sum_insert G he ∅
  have hZ (T : Finset E) : spinSum (onSet G T) ∅ = (onSet G T).Z := by simp [spinSum,monomial,Z]
  have hJ : spinJoint (onSet G S) ∅ (foot G e) = spinSum (onSet G S) (foot G e) := by
    simp [spinJoint,spinSum,monomial]
  rw [hZ,hZ,hJ] at hw
  rw [hw,gain,avg]
  have hz := (onSet G S).Z_pos
  field_simp

theorem gained (hK : ∀ i, 0 ≤ G.K i) (hh : ∀ v, 0 ≤ G.h v) (S : Finset E) (e : E) :
    1 ≤ gain G S e ∧ sinh (G.K e) ≤ gain G S e := by
  have ht := gks₁ (onSet G S) (onK G hK S) hh (foot G e)
  have hs : 0 ≤ sinh (G.K e) := sinh_nonneg_iff.mpr (hK e)
  have hu : sinh (G.K e) ≤ cosh (G.K e) := by
    rw [sinh_eq,cosh_eq]
    linarith [exp_pos (-G.K e)]
  exact ⟨(one_le_cosh _).trans (le_add_of_nonneg_right (mul_nonneg hs ht)),
    hu.trans (le_add_of_nonneg_right (mul_nonneg hs ht))⟩

theorem increment (hK : ∀ i, 0 ≤ G.K i) (hh : ∀ v, 0 ≤ G.h v) (he : e ∉ S)
    (A : Finset V) :
    0 ≤ avg (onSet G (insert e S)) A - avg (onSet G S) A ∧
    avg (onSet G (insert e S)) A - avg (onSet G S) A ≤ cov (onSet G S) A (foot G e) := by
  obtain ⟨hu,hv⟩ := gained G hK hh S e
  have hg : 0 < gain G S e := by linarith
  have ht := gks₂ (onSet G S) (onK G hK S) hh A (foot G e)
  have hs := sinh_nonneg_iff.mpr (hK e)
  have hz := (onSet G S).Z_pos
  have hc : (avg (onSet G (insert e S)) A - avg (onSet G S) A) * gain G S e =
      sinh (G.K e) * cov (onSet G S) A (foot G e) := by
    unfold cov avg
    rw [sum_insert G he,Z_insert G he,sub_mul,div_mul_eq_mul_div,mul_div_mul_right _ _ hg.ne']
    unfold gain avg
    field_simp
    ring
  exact ⟨nonneg_of_mul_nonneg_left (hc.symm ▸ mul_nonneg hs ht : 0 ≤ _ * gain G S e) hg,
    le_of_mul_le_mul_right (hc.le.trans ((mul_le_mul_of_nonneg_right hv ht).trans_eq
      (mul_comm _ _))) hg⟩

end FieldParity.Local
#print axioms FieldParity.Local.foot_eval
#print axioms FieldParity.Local.weight_insert
#print axioms FieldParity.Local.Z_insert
#print axioms FieldParity.Local.gained
#print axioms FieldParity.Local.increment
