import CloseCompareSeam

/-! Seam comparison for a component law that gains a factor only on
large components. The size hypothesis is automatic after disintegration. -/
noncomputable section
namespace FieldParity.Local.Zero
open Finset IsingCover FieldGlue.Box
open scoped Classical

theorem marked_large {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
    (G : Graph V E) {f : Mask E} {t : ℕ} (hl : FieldColor.Local G f t) (x : V) :
    ConeMass.Chart.mass G ∅ (markedOdd f x) =
      ConeMass.Chart.mass G ∅ (fun b => markedOdd f x b ∧ t ≤ b.1.card) := by
  rw [ConeMass.disintegrate_at (u:=x) G _ (fun _ _ h => h.1),
      ConeMass.disintegrate_at (u:=x) G _ (fun _ _ h => h.1.1)]
  apply congrArg (· / G.Z^2)
  apply sum_congr _ (fun _ _ => rfl)
  ext a
  simp only [mem_filter,mem_univ,true_and]
  constructor
  · rintro ⟨he,hm⟩
    obtain ⟨ha,hr⟩ := (read_odd G f x a).mp ⟨he,hm⟩
    exact ⟨he,hm,odd_size G a hl ha hr⟩
  exact fun h => ⟨h.1,h.2.1⟩

theorem compare_cut_factor {κ h h' : ℝ} {t n m : ℕ} [NeZero t] [NeZero n] [NeZero m]
    (w : Plane n m) (hk : 0 ≤ κ) (hh : 0 ≤ h) (hh' : 0 ≤ h')
    (q : ℝ) (hq : 0 ≤ q)
    (hm : ∀ P : ConeMass.Mark (Pt t n m) (Edge t n m) → Prop, (∀ a, P a → t ≤ a.1.card) →
      ConeMass.Chart.mass (lattice t w κ h') ∅ P ≤
        q * ConeMass.Chart.mass (lattice t w κ h) ∅ P) :
    1 - (lattice t w κ h').coverZ (FieldGlue.Box.cut t n m) / (lattice t w κ h').Z^2 ≤
      (n:ℝ)*m * (q * (1 - (lattice t w κ h).coverZ (FieldGlue.Box.cut t n m) /
        (lattice t w κ h).Z^2)) := by
  have hd : (Fintype.card (Plane n m):ℝ) = (n:ℝ)*m := by simp [Plane]
  rw [←hd]
  apply compare_at_sites (lattice t w κ h) (lattice t w κ h')
    (fun _ => hk) (fun _ => hh) (fun _ => hk) (fun _ => hh') _
    (fun i : Plane n m => (0,i)) q hq
  · intro i
    rw [marked_large _ (FieldGlue.Box.small w κ h'),marked_large _ (FieldGlue.Box.small w κ h)]
    exact hm _ (fun _ h => h.2)
  intro a he z hz
  obtain ⟨x,hx,hi⟩ := visits_layer w a he hz 0
  refine ⟨x.2,?_⟩
  rw [←hi]
  exact hx

end FieldParity.Local.Zero
#print axioms FieldParity.Local.Zero.marked_large
#print axioms FieldParity.Local.Zero.compare_cut_factor
