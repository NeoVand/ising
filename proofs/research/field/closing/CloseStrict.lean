import ZeroFree
import LocalResults
import ZeroTest

/-! A finite test controls the bulk tail and the full shell remainder. -/
noncomputable section
namespace FieldParity.Local.Zero
open Finset IsingCover Real Filter Topology IsingWind.Flat TilePressure
open scoped Classical
variable {κ : ℝ} {r : ℕ} {x : Cubic}

theorem outside_sum (hk : 0 ≤ κ) (hf : passes κ r) (n : ℕ) (s : Finset Cubic)
    (hout : ∀ y ∈ s, y ∉ cube (n*(r+1))) :
    ∑ y ∈ s, two κ 0 y ≤ budget (r+1) * exp (-(n:ℝ)) := by
  have ht := tendsto_finsetSum (s:=s) (fun y _ =>
    limit 0 (cubicK κ) le_rfl (cubic_pos hk) (pair y 0))
  apply le_of_tendsto ht
  filter_upwards [eventually_ge_atTop (insert (0:Cubic) s)] with Λ hL
  obtain ⟨h0,hS⟩ := insert_subset_iff.mp hL
  let a : Λ := ⟨0,h0⟩
  let D : Finset Λ := s.subtype (· ∈ Λ)
  have hD : D ⊆ univ \ (free κ Λ).balls (n*(r+1)) a := by
    intro y hy
    refine mem_sdiff.mpr ⟨mem_univ _,?_⟩
    intro hm
    obtain ⟨v,hv,he⟩ := (free κ Λ).inside.mp hm
    change y.val = (0:Cubic)+v at he
    rw [zero_add] at he
    exact hout y.val (mem_subtype.mp hy) (he.symm ▸ hv)
  have hg : ∀ e, 0 ≤ (boxNet 0 (cubicK κ) Λ).K e :=
    fun e => cubic_pos hk e.1.val e.2.val
  apply le_trans _ (outside_estimate _ hg (fun _ => le_rfl)
    (free κ Λ).growth (free_contract hk hf Λ) n a)
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg hD
    (fun y _ _ => gks₁ _ hg (fun _ => le_rfl) (pair a y)))
  apply le_of_eq
  symm
  apply sum_bij (fun y _ => y.val)
  · exact fun _ hy => mem_subtype.mp hy
  · exact fun _ _ _ _ h => Subtype.ext h
  · exact fun y hy => ⟨⟨y,hS hy⟩,mem_subtype.mpr hy,rfl⟩
  · exact fun y _ => (Suscept.pair_read h0 y).symm

theorem outside_two (hk : 0 ≤ κ) (hf : passes κ r) {n : ℕ}
    (hout : x ∉ cube (n*(r+1))) :
    two κ 0 x ≤ budget (r+1) * exp (-(n:ℝ)) := by
  simpa only [sum_singleton] using outside_sum hk hf n {x} (by simpa using hout)

theorem remainder (hk : 0 ≤ κ) (hf : passes κ r) (hx : x ≠ 0)
    {m n : ℕ} (hm : n*(r+1) ≤ m) :
    0 ≤ C 0 (cubicK κ) x 0 - partialMass κ 0 x m ∧
    C 0 (cubicK κ) x 0 - partialMass κ 0 x m ≤ budget (r+1) * exp (-(n:ℝ)) := by
  refine ⟨sub_nonneg.mpr (partial_le hk le_rfl hx m),
    (shell_bound hk le_rfl hx m).trans ?_⟩
  apply le_trans _ (outside_sum hk hf n (shell m)
    (fun _ hy h => (mem_sdiff.mp hy).2 (World.sub hm h)))
  exact sum_le_sum fun y _ => mul_le_of_le_one_left (two_nonneg hk le_rfl y) (moment_le _ _ _)

end FieldParity.Local.Zero
#print axioms FieldParity.Local.Zero.outside_sum
#print axioms FieldParity.Local.Zero.outside_two
#print axioms FieldParity.Local.Zero.remainder
