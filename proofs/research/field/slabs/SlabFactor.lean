import SlabMany

/-! Slab estimates for the physical cubic lattice. -/
noncomputable section
namespace FieldParity.Local.Slabs
open IsingCover Finset Real Filter Topology IsingWind.Flat TilePressure
open scoped Classical
variable {κ h : ℝ}

abbrev Bond := Cubic × Cubic

def tokens (f : State → ℝ) (e : Bond) : List Pattern → ℝ
  | [] => 1
  | p::ps => f (p.state e) * tokens f e ps

def slots : List Pattern → ℕ
  | [] => 0
  | p::ps => p.sites.card + slots ps

def rowsList (x : Content) := x.1 :: x.2

def score (κ : ℝ) (e : Bond) (s : State) := c (cubicK κ e.1 e.2) s

theorem score_bounds (hk : 0 ≤ κ) (e : Bond) (s : State) :
    0 ≤ score κ e s ∧ score κ e s ≤ exp (2*κ) := by
  have hp := cubic_pos hk e.1 e.2
  have hu : cubicK κ e.1 e.2 ≤ κ := by unfold cubicK; split <;> simp [hk]
  refine ⟨c_nonneg hp _,?_⟩
  have he : exp (- (2 * cubicK κ e.1 e.2)) ≤ exp (2 * cubicK κ e.1 e.2) :=
    exp_le_exp.mpr (by linarith)
  have ht := exp_pos (- (2 * cubicK κ e.1 e.2))
  have hb : exp (2 * cubicK κ e.1 e.2) ≤ exp (2 * κ) := exp_le_exp.mpr (by linarith)
  rcases s with _|(_|_)
  · exact one_le_exp_iff.mpr (by positivity)
  · unfold score
    rw [c,cosh_eq]
    linarith
  unfold score
  rw [c,sinh_eq]
  linarith

theorem wide (κ : ℝ) {P : Pattern} {D : Finset Cubic} (h₁ : P.sites ⊆ D) :
    (∏ e ∈ D ×ˢ D, score κ e (P.state e)) = P.raw κ := by
  symm
  apply prod_subset (product_subset_product h₁ h₁)
  intro e _ he
  have hm : P.state e = none := by
    by_contra hm
    exact he (mem_product.mpr (P.confined _ hm))
  simp [hm,c]

theorem factors_nn (hk : 0 ≤ κ) (ps : List Pattern) : 0 ≤ factors κ ps := by
  induction ps with
  | nil => exact zero_le_one
  | cons p ps ih => exact mul_nonneg (atom_nonneg hk _) ih

theorem raw_le (hk : 0 ≤ κ) {D : Finset Cubic} (ps : List Pattern)
    (hd : ∀ P ∈ ps, P.sites ⊆ D) :
    (∏ e ∈ D ×ˢ D, tokens (score κ e) e ps) ≤ 2^(slots ps) * factors κ ps := by
  induction ps with
  | nil => simp [tokens,slots,factors]
  | cons P ps ih =>
    have hf := ih (fun Q h => hd Q (List.mem_cons_of_mem _ h))
    have hr : 0 ≤ P.raw κ := prod_nonneg fun e _ => c_nonneg (cubic_pos hk _ _) _
    have he : P.raw κ ≤ 2^P.sites.card * atom κ P := by
      rw [atom,internal,mul_div_cancel₀ _ (by positivity : (2:ℝ)^P.sites.card ≠ 0)]
      linarith
    simp only [tokens,prod_mul_distrib,wide κ (hd _ (List.mem_cons_self ..)),slots,
      factors,pow_add]
    rw [mul_mul_mul_comm (2^_ : ℝ)]
    exact mul_le_mul he hf (prod_nonneg (fun e _ => by
      clear hf ih hd
      induction ps with
      | nil => exact zero_le_one
      | cons p ps ih => exact mul_nonneg (score_bounds hk _ _).1 ih)) (hr.trans he)

variable {I : Type} [Fintype I]

/-- A state partition, independent of coupling and field. The last line
requires conservation of both kinds of occupied bond separately. -/
structure Cut (P : Pattern) (x : I → Content) (T : Finset Bond) : Prop where
  cover : P.sites = univ.biUnion (fun i => support (x i))
  size : P.sites.card = ∑ i, slots (rowsList (x i))
  inside : ∀ i, ∀ Q ∈ rowsList (x i), Q.sites ⊆ P.sites
  labels : ∀ e ∈ P.sites ×ˢ P.sites, ∀ f : State → ℝ, f none = 1 →
    f (P.state e) = (if e ∈ T then f (P.state e) else 1) *
      ∏ i, tokens f e (rowsList (x i))

theorem cut_cost (hk : 0 ≤ κ) {P : Pattern} {x : I → Content} {T : Finset Bond}
    (ht : Cut P x T) :
    atom κ P ≤ 2 * exp (2*κ)^T.card * ∏ i, bare κ (x i) := by
  let W := P.sites ×ˢ P.sites
  have h₁ : P.raw κ = ∏ e ∈ W, ((if e ∈ T then score κ e (P.state e) else 1) *
      ∏ i, tokens (score κ e) e (rowsList (x i))) :=
    prod_congr rfl fun e he => ht.labels e he (score κ e) rfl
  have h₂ : (∏ e ∈ W, if e ∈ T then score κ e (P.state e) else 1) ≤ exp (2*κ)^T.card := by
    rw [←prod_filter]
    exact (prod_le_prod₀ (fun _ _ => (score_bounds hk _ _).1)
      (fun _ _ => (score_bounds hk _ _).2)).trans
      (by
        rw [prod_const]
        exact pow_le_pow_right₀ (one_le_exp_iff.mpr (by positivity : 0 ≤ 2*κ)) (card_le_card (fun _ he => (mem_filter.mp he).2)))
  have hn (ps : List Pattern) (e : Bond) : 0 ≤ tokens (score κ e) e ps := by
    induction ps with
    | nil => exact zero_le_one
    | cons p ps ih => exact mul_nonneg (score_bounds hk _ _).1 ih
  rw [prod_mul_distrib,prod_comm (s:=W) (t:=univ)] at h₁
  have h₃ := mul_le_mul h₂ (prod_le_prod₀
    (fun i _ => prod_nonneg (fun e _ => hn (rowsList (x i)) e))
    (fun i (_ : i ∈ univ) => raw_le hk _ (ht.inside i)))
    (prod_nonneg (fun _ _ => prod_nonneg (fun _ _ => hn _ _))) (by positivity)
  rw [prod_mul_distrib,prod_pow_eq_pow_sum,←ht.size] at h₃
  rw [atom,internal,h₁,div_le_iff₀ (by positivity)]
  apply (mul_le_mul_of_nonneg_right h₃ (by norm_num : (0:ℝ) ≤ 2)).trans_eq
  change (exp (2*κ)^T.card * (2^P.sites.card * ∏ i, bare κ (x i))) * 2 = _
  ring

end FieldParity.Local.Slabs
#print axioms FieldParity.Local.Slabs.cut_cost
