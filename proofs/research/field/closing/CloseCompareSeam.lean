import CloseCompareMark

/-! Seam comparison through any family of sites hitting the odd
components. The cost for the rectangular torus is one transverse
area, independent of the longitudinal length and of the shift. -/
noncomputable section
namespace FieldParity.Local.Zero
open Finset IsingCover IsingCover.Graph FieldGlue.Box
open scoped Classical
variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]

theorem marked_odd_le (G : Graph V E) (hg : ∀ e, 0 ≤ G.K e) (hh : ∀ v, 0 ≤ G.h v)
    (f : Mask E) (x : V) :
    ConeMass.Chart.mass G ∅ (markedOdd f x) ≤ 1 - G.coverZ f / G.Z^2 := by
  rw [marked_odd_mass,deficit,←sum_filter]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  apply sum_le_sum_of_subset_of_nonneg _ (fun a _ _ => mass_nonneg G hg hh a)
  intro a ha
  obtain ⟨hu,he,hr⟩ := mem_filter.mp ha
  exact mem_filter.mpr ⟨hu,he,(odd_iff G a f).mpr ⟨_,hr⟩⟩

theorem compare_at_sites {I : Type} [Fintype I] (G H : Graph V E)
    (hg : ∀ e, 0 ≤ G.K e) (hh : ∀ v, 0 ≤ G.h v)
    (hg' : ∀ e, 0 ≤ H.K e) (hh' : ∀ v, 0 ≤ H.h v)
    (f : Mask E) (u : I → V) (q : ℝ) (hq : 0 ≤ q)
    (hm : ∀ i, ConeMass.Chart.mass H ∅ (markedOdd f (u i)) ≤
        q * ConeMass.Chart.mass G ∅ (markedOdd f (u i)))
    (hu : ∀ a, FieldParity.Empty H a → ∀ z ∈ odd H a f, ∃ i, rep H a (u i) = z) :
    1 - H.coverZ f / H.Z^2 ≤ (Fintype.card I:ℝ) * (q * (1 - G.coverZ f / G.Z^2)) := by
  calc
    _ ≤ ∑ i, ConeMass.Chart.mass H ∅ (markedOdd f (u i)) := by
      simp only [marked_odd_mass]
      rw [deficit,←sum_div]
      apply div_le_div_of_nonneg_right _ (sq_nonneg _)
      simp only [sum_filter]
      rw [sum_comm (s:=univ (α:=I))]
      apply sum_le_sum
      intro a _
      have hp (i : I) (_ : i ∈ univ) :
          0 ≤ if FieldParity.Empty H a ∧ rep H a (u i) ∈ odd H a f then mass H a else 0 :=
        ite_nonneg (mass_nonneg H hg' hh' a) le_rfl
      split
      · rename_i h
        obtain ⟨z,hz⟩ := (odd_iff H a f).mp h.2
        obtain ⟨i,hi⟩ := hu a h.1 z hz
        have hu' := single_le_sum hp (mem_univ i)
        rw [ite_eq_left (show FieldParity.Empty H a ∧ rep H a (u i) ∈ odd H a f from
          ⟨h.1,hi.symm ▸ hz⟩)] at hu'
        exact hu'
      exact sum_nonneg hp
    _ ≤ ∑ _ : I, q * (1 - G.coverZ f / G.Z^2) :=
      sum_le_sum fun i _ => (hm i).trans
        (mul_le_mul_of_nonneg_left (marked_odd_le G hg hh f (u i)) hq)
    _ = _ := by rw [sum_const,card_univ,nsmul_eq_mul]

theorem compare_deficit (G H : Graph V E)
    (hg : ∀ e, 0 ≤ G.K e) (hh : ∀ v, 0 ≤ G.h v)
    (hg' : ∀ e, 0 ≤ H.K e) (hh' : ∀ v, 0 ≤ H.h v)
    (hm : ∀ P : ConeMass.Mark V E → Prop,
      ConeMass.Chart.mass H ∅ P ≤ ConeMass.Chart.mass G ∅ P) (f : Mask E) :
    1 - H.coverZ f / H.Z^2 ≤ (Fintype.card V:ℝ) * (1 - G.coverZ f / G.Z^2) := by
  rw [←one_mul (1 - G.coverZ f / G.Z^2)]
  apply compare_at_sites G H hg hh hg' hh' f id 1 zero_le_one (fun _ => (hm _).trans_eq (one_mul _).symm)
  intro a _ z hz
  exact ⟨z,((mem_odd H a f z).mp hz).1.1⟩

theorem compare_cut {κ h h' : ℝ} {t n m : ℕ} [NeZero t] [NeZero n] [NeZero m]
    (w : Plane n m) (hk : 0 ≤ κ) (hh : 0 ≤ h) (hh' : 0 ≤ h')
    (hm : ∀ P, ConeMass.Chart.mass (lattice t w κ h') ∅ P ≤
      ConeMass.Chart.mass (lattice t w κ h) ∅ P) :
    1 - (lattice t w κ h').coverZ (FieldGlue.Box.cut t n m) / (lattice t w κ h').Z^2 ≤
      (n:ℝ)*m * (1 - (lattice t w κ h).coverZ (FieldGlue.Box.cut t n m) /
        (lattice t w κ h).Z^2) := by
  have hd : (Fintype.card (Plane n m):ℝ) = (n:ℝ)*m := by simp [Plane]
  rw [←hd,←one_mul (1 - (lattice t w κ h).coverZ (FieldGlue.Box.cut t n m) /
    (lattice t w κ h).Z^2)]
  apply compare_at_sites (lattice t w κ h) (lattice t w κ h')
    (fun _ => hk) (fun _ => hh) (fun _ => hk) (fun _ => hh') _
    (fun i : Plane n m => (0,i)) 1 zero_le_one (fun _ => (hm _).trans_eq (one_mul _).symm)
  intro a he z hz
  obtain ⟨x,hx,hi⟩ := visits_layer w a he hz 0
  refine ⟨x.2,?_⟩
  rw [←hi]
  exact hx

end FieldParity.Local.Zero
#print axioms FieldParity.Local.Zero.marked_odd_le
#print axioms FieldParity.Local.Zero.compare_at_sites
#print axioms FieldParity.Local.Zero.compare_deficit
#print axioms FieldParity.Local.Zero.compare_cut
