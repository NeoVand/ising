import ConeDensity

/-! Actual rectangular boxes, with arbitrary finite vertex and edge
labels. The transverse max metric is used internally. A point of
aperture B in this metric has Euclidean aperture at most 2B. -/
noncomputable section
open Finset IsingCover
open scoped Classical
namespace ConeMass
variable {V E : Type} {H : Chart V (ℤ × ℤ)} {G : Graph V E}

def dist₁ (a b : ℤ × ℤ) := |a.1-b.1| + |a.2-b.2|
def Between (a b c : ℤ) := min a c ≤ b ∧ b ≤ max a c

def Neighbor (H : Chart V (ℤ × ℤ)) (u v : V) :=
  |H.height u-H.height v| + dist₁ (H.xy u) (H.xy v) = 1

structure Box (H : Chart V (ℤ × ℤ)) (G : Graph V E) : Prop where
  adjacent : ∀ e, Neighbor H (G.src e) (G.dst e)
  simple : Function.Injective (fun e => (G.src e,G.dst e))
  full : ∀ v w, Neighbor H v w →
    ∃ e, (G.src e = v ∧ G.dst e = w) ∨ (G.dst e = v ∧ G.src e = w)
  rectangle : ∀ v z a b, Between (H.xy v).1 a (H.xy z).1 →
    Between (H.xy v).2 b (H.xy z).2 → ∃ w, H.height w = H.height v ∧ H.xy w = (a,b)

theorem d₁_nonnegative (a b : ℤ × ℤ) : 0 ≤ dist₁ a b :=
  add_nonneg (abs_nonneg _) (abs_nonneg _)

theorem metric_le {a b : ℤ × ℤ} {r : ℤ} (h : dist₁ a b ≤ r) :
    dist a b ≤ (r:ℝ) := by
  rw [Prod.dist_eq,Int.dist_eq',Int.dist_eq',max_le_iff]
  exact_mod_cast (show |a.1-b.1| ≤ r ∧ |a.2-b.2| ≤ r by
    unfold dist₁ at h
    have := abs_nonneg (a.1-b.1)
    have := abs_nonneg (a.2-b.2)
    omega)

theorem Box.height (hb : Box H G) : H.Adjacent G := by
  intro e
  rw [abs_sub_comm]
  exact (le_add_of_nonneg_right (d₁_nonnegative _ _)).trans_eq (hb.adjacent e)

theorem Box.lip (hb : Box H G) : H.Lip G := by
  intro e
  have h : dist₁ (H.xy (G.src e)) (H.xy (G.dst e)) ≤ 1 :=
    (le_add_of_nonneg_left (abs_nonneg _)).trans_eq (hb.adjacent e)
  simpa using metric_le h

private theorem shift {a b : ℤ} (h : a ≠ b) :
    ∃ c, Between a c b ∧ |a-c| = 1 ∧ |b-c| < |b-a| := by
  rcases lt_or_gt_of_ne h with h|h
  · refine ⟨a+1,?_,?_,?_⟩ <;> simp [Between,abs_eq_max_neg] <;> omega
  · refine ⟨a-1,?_,?_,?_⟩ <;> simp [Between,abs_eq_max_neg] <;> omega

theorem closer {a b : ℤ × ℤ} (h : a ≠ b) :
    ∃ c : ℤ × ℤ, Between a.1 c.1 b.1 ∧ Between a.2 c.2 b.2 ∧
      dist₁ a c = 1 ∧ dist₁ b c < dist₁ b a ∧ dist b c ≤ dist b a := by
  by_cases ht : a.1 = b.1
  · obtain ⟨d,hd,he,hg⟩ := shift (show a.2 ≠ b.2 from fun hh => h (Prod.ext ht hh))
    refine ⟨(a.1,d),⟨min_le_left _ _,le_max_left _ _⟩,hd,by simp [dist₁,he],?_,?_⟩
    · simpa [dist₁] using hg
    · simp only [Prod.dist_eq,Int.dist_eq']
      exact max_le_max le_rfl (by exact_mod_cast hg.le)
  obtain ⟨d,hd,he,hg⟩ := shift ht
  refine ⟨(d,a.2),hd,⟨min_le_left _ _,le_max_left _ _⟩,by simp [dist₁,he],?_,?_⟩
  · simpa [dist₁] using hg
  · simp only [Prod.dist_eq,Int.dist_eq']
    exact max_le_max (by exact_mod_cast hg.le) le_rfl

theorem Box.cell_step (hb : Box H G) {R : ℝ} {z v w : V} (hv : H.cell R z v)
    (hw : H.cell R z w) (he : Neighbor H v w) : Path G (H.join R G z) v w := by
  obtain ⟨e,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ := hb.full _ _ he
  · exact .step _ ⟨hv,hw⟩
  · exact (Path.step _ ⟨hw,hv⟩).symm

theorem Box.faces (hb : Box H G) (z : V) {R : ℝ} (hR : 0 ≤ R) : H.connected R G z := by
  suffices ∀ d : ℕ, ∀ v, H.cell R z v → dist₁ (H.xy z) (H.xy v) = (d:ℤ) →
      Path G (H.join R G z) v z by
    intro v hv
    exact this _ _ hv (Int.toNat_of_nonneg (d₁_nonnegative _ _)).symm
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro v hv he
    by_cases hh : H.height v = H.height z
    · rw [hv.2 hh]
      exact .refl _
    by_cases h : H.xy v = H.xy z
    · have ht := Chart.band_mem.mp hv.1.1
      have hi := abs_pos.mpr (sub_ne_zero.mpr hh)
      apply hb.cell_step hv (H.self_cell hR z)
      simp [Neighbor,h,dist₁]
      omega
    obtain ⟨a,h₁,h₂,h₃,h₄,h₅⟩ := closer h
    obtain ⟨w,hw,ha⟩ := hb.rectangle _ _ _ _ h₁ h₂
    have hcell : H.cell R z w := by
      rw [Chart.cell,Chart.hits,hw,ha]
      exact ⟨⟨hv.1.1,h₅.trans hv.1.2⟩,fun h => (hh h).elim⟩
    have hstep : Neighbor H v w := by simp [Neighbor,hw,ha,h₃]
    apply (hb.cell_step hv hcell hstep).trans
    have hn := d₁_nonnegative (H.xy z) (H.xy w)
    rw [←show H.xy w = a from ha] at h₄
    exact ih (dist₁ (H.xy z) (H.xy w)).toNat (by omega) w hcell
      (Int.toNat_of_nonneg hn).symm

end ConeMass
#print axioms ConeMass.Box.height
#print axioms ConeMass.Box.lip
#print axioms ConeMass.Box.faces
