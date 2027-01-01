import SlabCross
import SlabTail

/-! Slab estimates for the physical cubic lattice. -/
noncomputable section
namespace FieldParity.Local.Slabs
open IsingCover Finset Real Filter Topology IsingWind.Flat TilePressure
open scoped Classical
variable {κ h : ℝ}

structure Row where
  upper : Finset Cubic
  lower : Finset Cubic
  gap : ℕ
  others : List Task
  odd : Odd lower.card
  disjoint : Disjoint upper lower
  levels : ∀ u ∈ upper, ∀ v ∈ lower, u 0 = v 0 + gap

def Row.accepts (r : Row) (x : Pattern × List Pattern) :=
  Piece (r.upper ∪ r.lower) x.1 ∧ Works x.1.sites r.others x.2
def rowMass (κ h : ℝ) (x : Pattern × List Pattern) :=
  atom κ x.1 * joint κ h x.1.sites x.2

theorem row_nonneg (hk : 0 ≤ κ) (h : ℝ) (x : Pattern × List Pattern) :
    0 ≤ rowMass κ h x := mul_nonneg (atom_nonneg hk _) (nonnegative hk _ _ _)

theorem one_row (hk : 0 < κ) (hh : 0 ≤ h) (r : Row) (F : Finset (Pattern × List Pattern))
    (hf : ∀ x ∈ F, r.accepts x) :
    ∑ x ∈ F, rowMass κ h x ≤
      r.upper.card * (r.lower.card:ℝ) * exp (-axial hk hh * r.gap) * bill h r.others := by
  have ha (p) (hp : p ∈ F.image Prod.fst) : Piece (r.upper ∪ r.lower) p := by
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hp
    exact (hf x hx).1
  apply le_trans (fiber_sum F Prod.fst (rowMass κ h) (fun p =>
    p.weight κ h * bill h r.others) ?_)
  · rw [←sum_mul]
    exact mul_le_mul_of_nonneg_right (crossing hk hh r.disjoint r.odd r.gap r.levels _ ha)
      (bill_pos _ _).le
  intro p _
  let U := F.filter fun x => x.1 = p
  have hi : Set.InjOn Prod.snd (U : Set (Pattern × List Pattern)) := by
    intro x hx y hy he
    exact Prod.ext ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm) he
  have hu (xs) (hx : xs ∈ U.image Prod.snd) : Works p.sites r.others xs := by
    obtain ⟨x,hx',rfl⟩ := mem_image.mp hx
    rw [←(mem_filter.mp hx').2]
    exact (hf x (mem_filter.mp hx').1).2
  have ht := tails hk.le hh p.sites r.others _ hu
  change _ ≤ atom κ p * tau κ h p.sites^2 * _
  rw [mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left ht (atom_nonneg hk.le p))
  rw [sum_image hi,mul_sum]
  apply sum_le_sum
  intro x hx
  rw [rowMass,(mem_filter.mp hx).2]

theorem one_penalty (h : ℝ) (s : ℕ) : penalty h s ≤ 1 := by
  rw [penalty,div_le_iff₀ (by have := cosh_pos (2*h); positivity)]
  linarith [one_le_pow₀ (one_le_cosh (2*h)) (n:=s)]

theorem normal_bill (h : ℝ) (as : List Task) : bill h as ≤ 1 := by
  induction as with
  | nil => exact le_rfl
  | cons a as ih => exact (mul_le_of_le_one_left (bill_pos h _).le (one_penalty _ _)).trans ih

theorem charged_bill (h : ℝ) (as : List Task) {s : ℕ}
    (hs : ∃ a ∈ as, s ≤ a.size) :
    bill h as ≤ 2 * exp (-log (cosh (2*h)) * s) := by
  induction as with
  | nil => simp at hs
  | cons a as ih =>
    obtain ⟨b,hb,he⟩ := hs
    rw [bill]
    rcases List.mem_cons.mp hb with rfl|hb
    · apply (mul_le_of_le_one_right (by
        have := cosh_pos (2*h)
        unfold penalty
        positivity) (normal_bill _ _)).trans
      rw [neg_mul,exp_neg,mul_comm (log _),exp_nat_mul,exp_log (cosh_pos _),
        ←div_eq_mul_inv,penalty]
      exact div_le_div_of_nonneg_left (by norm_num) (pow_pos (cosh_pos _) _)
        ((pow_le_pow_right₀ (one_le_cosh _) he).trans (le_add_of_nonneg_left zero_le_one))
    exact (mul_le_of_le_one_left (bill_pos h _).le (one_penalty _ _)).trans (ih ⟨b,hb,he⟩)

end FieldParity.Local.Slabs
#print axioms FieldParity.Local.Slabs.one_row
#print axioms FieldParity.Local.Slabs.charged_bill
