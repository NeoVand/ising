import SlabFactor

/-! Slab estimates for the physical cubic lattice. -/
noncomputable section
namespace FieldParity.Local.Slabs
open IsingCover Finset Real Filter Topology IsingWind.Flat TilePressure
open scoped Classical
variable {κ h : ℝ}

variable {I : Type} [Fintype I] [LinearOrder I]

def overhead (κ h L : ℝ) (n w : ℕ) :=
  2 * exp (2*κ)^w * (exp (loss κ h (6*L))^n)^2

theorem split_weight (hk : 0 ≤ κ) (hh : 0 ≤ h) {L : ℝ} (hl : 0 ≤ L)
    {P : Pattern} {x : I → Content} {T : Finset Bond}
    (ht : Cut P x T) (hs : separated (fun i => support (x i)) univ h L) :
    P.weight κ h ≤ overhead κ h L (Fintype.card I) T.card * ∏ i, rowMass κ h (x i) := by
  have hu := bound_tau hk hh _ _ hl hs
  rw [←ht.cover,card_univ] at hu
  have hn : 0 ≤ atom κ P := atom_nonneg hk P
  have hb := mul_le_mul (cut_cost hk ht)
    (pow_le_pow_left₀ (tau_strict hk hh _).le hu 2) (sq_nonneg _) (hn.trans (cut_cost hk ht))
  apply hb.trans_eq
  simp_rw [row_formula,prod_mul_distrib,prod_pow,overhead]
  ring

theorem fixed_record (hk : 0 < κ) (hh : 0 ≤ h) {L : ℝ} (hl : 0 ≤ L)
    (rows : I → Row) (F : Finset Pattern) (T : Finset Bond) (x : Pattern → I → Content)
    (S : Finset I) (l k : ℕ) (K : ℝ)
    (hi : Set.InjOn x F)
    (hc : ∀ P ∈ F, Cut P (x P) T)
    (hd : ∀ P ∈ F, separated (fun i => support (x P i)) univ h L)
    (ha : ∀ P ∈ F, ∀ i, (rows i).accepts (x P i))
    (hb : ∀ i, (rows i).upper.card * ((rows i).lower.card:ℝ) ≤ K)
    (hs : ∀ i ∈ S, flagged l (rows i))
    (ht : (∑ i, (rows i).gap) + 2*S.card = k) :
    exp (axial hk hh * k) * (∑ P ∈ F, P.weight κ h) ≤
      overhead κ h L (Fintype.card I) T.card *
      (K^Fintype.card I * (2 * exp (2*axial hk hh - log (cosh (2*h)) * l))^S.card) := by
  have he := many_tilted hk hh rows (F.image x) S l k K (by
    intro y hy
    obtain ⟨P,hP,rfl⟩ := mem_image.mp hy
    exact ha P hP) hb hs ht
  rw [sum_image hi] at he
  refine le_trans ?_ (mul_le_mul_of_nonneg_left he (by unfold overhead; positivity))
  rw [mul_left_comm,←mul_assoc]
  have hq := sum_le_sum (s:=F) (fun P hP => split_weight hk.le hh hl (hc _ hP) (hd _ hP))
  rw [← mul_sum] at hq
  exact (mul_le_mul_of_nonneg_left hq (exp_pos _).le).trans_eq (by ring)

end FieldParity.Local.Slabs
#print axioms FieldParity.Local.Slabs.split_weight
#print axioms FieldParity.Local.Slabs.fixed_record
