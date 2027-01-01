import SlabBulk
import SlabProduct

/-! Slab estimates for the physical cubic lattice. -/
noncomputable section
namespace FieldParity.Local.Slabs
open IsingCover Finset Real Filter Topology IsingWind.Flat TilePressure
open scoped Classical
variable {κ h : ℝ}

variable {I : Type} [LinearOrder I]

def separated (D : I → Finset Cubic) (S : Finset I) (h L : ℝ) :=
  ∀ i ∈ S, (∃ j ∈ S, i < j) → ∃ s : ℤ,
    (∀ v ∈ D i, v 0 ≤ s) ∧
    (∀ j ∈ S, i < j → ∀ v ∈ D j, s < v 0) ∧ profile h (S.biUnion D) s ≤ L

theorem separated.subset {D : I → Finset Cubic} {S T : Finset I} {L : ℝ}
    (h₁ : separated D S h L) (h₂ : T ⊆ S) : separated D T h L := by
  rintro i hi ⟨j,hj,he⟩
  obtain ⟨s,ha,hb,hc⟩ := h₁ i (h₂ hi) ⟨j,h₂ hj,he⟩
  exact ⟨s,ha,fun l hl => hb l (h₂ hl),
    (profile_mono h (biUnion_subset_biUnion_of_subset_left D h₂) s).trans hc⟩

theorem loss_nn (hk : 0 ≤ κ) (h : ℝ) {D : ℝ} (hd : 0 ≤ D) : 0 ≤ loss κ h D := by
  unfold loss
  positivity

theorem bound_tau (hk : 0 ≤ κ) (hh : 0 ≤ h) (D : I → Finset Cubic)
    (S : Finset I) {L : ℝ} (hl : 0 ≤ L) (hsep : separated D S h L) :
    tau κ h (S.biUnion D) ≤
      exp (loss κ h (6*L))^S.card * ∏ i ∈ S, tau κ h (D i) := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl | hs
    · simp [empty_tau hk hh]
    let i := S.min' hs
    have hi : i ∈ S := min'_mem _ hs
    let T := S.erase i
    have ht : T ⊂ S := erase_ssubset hi
    have hu (j) (hj : j ∈ T) : i < j :=
      lt_of_le_of_ne (min'_le _ _ (mem_erase.mp hj).2) (mem_erase.mp hj).1.symm
    have he : S = insert i T := (insert_erase hi).symm
    have hb := ih T ht (hsep.subset ht.1)
    have heq : S.biUnion D = D i ∪ T.biUnion D := by rw [he,biUnion_insert]
    have hp : 0 < tau κ h (D i) := tau_strict hk hh _
    have hx : tau κ h (S.biUnion D) ≤
        tau κ h (D i) * tau κ h (T.biUnion D) * exp (loss κ h (6*L)) := by
      rcases T.eq_empty_or_nonempty with h₀ | ⟨j,hj⟩
      · rw [heq,h₀,biUnion_empty,union_empty,empty_tau hk hh,mul_one]
        exact le_mul_of_one_le_right hp.le
          (one_le_exp_iff.mpr (loss_nn hk _ (by positivity)))
      obtain ⟨s,ha,hb,hc⟩ := hsep i hi ⟨j,ht.1 hj,hu j hj⟩
      rw [heq] at hc ⊢
      apply split_tau hk hh ha _ hc
      intro v hv
      obtain ⟨a,hA,hv⟩ := mem_biUnion.mp hv
      exact hb _ (ht.1 hA) (hu a hA) v hv
    apply hx.trans
    apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb hp.le) (exp_pos _).le).trans_eq
    have hn : i ∉ T := by simp [T]
    rw [he,card_insert_of_notMem hn,prod_insert hn,pow_succ]
    ring

def whole : Finset Cubic → List Pattern → Finset Cubic
  | D, [] => D
  | D, p::ps => whole (D ∪ p.sites) ps

def factors (κ : ℝ) : List Pattern → ℝ
  | [] => 1
  | p::ps => atom κ p * factors κ ps

theorem joint_split (κ h : ℝ) (D : Finset Cubic) (ps : List Pattern) :
    joint κ h D ps = factors κ ps * tau κ h (whole D ps)^2 := by
  induction ps generalizing D with
  | nil => simp [whole,joint,factors]
  | cons p ps ih => rw [joint,ih,whole,factors,mul_assoc]

def support (x : Content) := whole x.1.sites x.2
def bare (κ : ℝ) (x : Content) := atom κ x.1 * factors κ x.2

theorem row_formula (κ h : ℝ) (x : Content) :
    rowMass κ h x = bare κ x * tau κ h (support x)^2 := by
  rw [rowMass,joint_split,bare,mul_assoc,support]

end FieldParity.Local.Slabs
#print axioms FieldParity.Local.Slabs.bound_tau
#print axioms FieldParity.Local.Slabs.row_formula
