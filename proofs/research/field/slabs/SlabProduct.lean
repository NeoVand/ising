import SlabRow

/-! Slab estimates for the physical cubic lattice. -/
noncomputable section
namespace FieldParity.Local.Slabs
open IsingCover Finset Real Filter Topology IsingWind.Flat TilePressure
open scoped Classical
variable {κ h : ℝ}

abbrev Content := Pattern × List Pattern

variable {I : Type} [Fintype I]

theorem projected (hk : 0 ≤ κ) (h : ℝ) (F : Finset (I → Content)) :
    (∑ f ∈ F, ∏ i, rowMass κ h (f i)) ≤
      ∏ i, ∑ x ∈ F.image (fun f => f i), rowMass κ h x := by
  rw [prod_univ_sum (κ:=fun _ : I => Content)]
  apply sum_le_sum_of_subset_of_nonneg
  · intro f hf
    exact Fintype.mem_piFinset.mpr fun i => mem_image_of_mem (fun f => f i) hf
  exact fun f _ _ => prod_nonneg (fun _ _ => row_nonneg hk _ _)

def flagged (s : ℕ) (r : Row) := ∃ a ∈ r.others, s ≤ a.size

theorem slab_product (hk : 0 < κ) (hh : 0 ≤ h)
    (rows : I → Row) (F : Finset (I → Content)) (S : Finset I) (l : ℕ) (K : ℝ)
    (ha : ∀ f ∈ F, ∀ i, (rows i).accepts (f i))
    (hb : ∀ i, (rows i).upper.card * ((rows i).lower.card:ℝ) ≤ K)
    (hs : ∀ i ∈ S, flagged l (rows i)) :
    (∑ f ∈ F, ∏ i, rowMass κ h (f i)) ≤
      K^Fintype.card I * exp (-axial hk hh * (∑ i, ((rows i).gap:ℝ))) *
       (2 * exp (-log (cosh (2*h)) * l))^S.card := by
  let c := 2 * exp (-log (cosh (2*h)) * l)
  let b := fun i => if i ∈ S then c else 1
  have he : c^S.card = ∏ i, b i := by
    unfold b
    rw [←prod_filter]
    simp
  rw [he,Finset.mul_sum,exp_sum,←card_univ,←prod_const,←prod_mul_distrib,←prod_mul_distrib]
  apply (projected hk.le h F).trans
  refine prod_le_prod₀ (fun i _ => sum_nonneg (fun _ _ => row_nonneg hk.le _ _)) ?_
  intro i _
  have hx := one_row hk hh (rows i) (F.image (fun f => f i)) (by
    intro x hx
    obtain ⟨f,hf,rfl⟩ := mem_image.mp hx
    exact ha _ hf i)
  apply hx.trans
  have hn : 0 ≤ K := le_trans (by positivity) (hb i)
  refine mul_le_mul (mul_le_mul_of_nonneg_right (hb i) (exp_pos _).le) ?_
    (bill_pos _ _).le (by positivity)
  unfold b
  split
  · rename_i hi
    exact charged_bill _ _ (hs _ hi)
  exact normal_bill _ _

theorem many_tilted (hk : 0 < κ) (hh : 0 ≤ h)
    (rows : I → Row) (F : Finset (I → Content)) (S : Finset I) (l k : ℕ) (K : ℝ)
    (ha : ∀ f ∈ F, ∀ i, (rows i).accepts (f i))
    (hb : ∀ i, (rows i).upper.card * ((rows i).lower.card:ℝ) ≤ K)
    (hs : ∀ i ∈ S, flagged l (rows i))
    (ht : (∑ i, (rows i).gap) + 2*S.card = k) :
    exp (axial hk hh * k) * (∑ f ∈ F, ∏ i, rowMass κ h (f i)) ≤
      K^Fintype.card I * (2 * exp (2*axial hk hh - log (cosh (2*h)) * l))^S.card := by
  apply (mul_le_mul_of_nonneg_left (slab_product hk hh rows F S l K ha hb hs) (exp_pos _).le).trans_eq
  rw [←Nat.cast_sum,←ht,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,mul_pow,mul_pow,
    ←exp_nat_mul,←exp_nat_mul]
  set a := axial hk hh
  set d := ((∑ i, (rows i).gap):ℝ)
  generalize log (cosh (2*h)) = y
  rw [show 2*a-y*l = (2*a)+(-y*l) by ring,mul_add (S.card:ℝ),exp_add]
  rw [mul_add a,exp_add,neg_mul,exp_neg]
  have he : a * (2*(S.card:ℝ)) = S.card*(2*a) := by ring
  rw [he]
  field_simp

end FieldParity.Local.Slabs
#print axioms FieldParity.Local.Slabs.slab_product
#print axioms FieldParity.Local.Slabs.many_tilted
