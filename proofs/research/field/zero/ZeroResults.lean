import ZeroBridge
import ZeroTest
import CloseTorus
noncomputable section
namespace FieldParity.Local.Zero
open Finset IsingCover Real Filter Topology IsingWind.Flat
open scoped Classical
variable {V E : Type} [DecidableEq V]

open FieldGlue.Box

/-- The same c works for every h ≥ 0, all sources, all diluted bonds,
every finite free set and every sufficiently wide translated torus. -/
structure Certificate (κ c : ℝ) (r : ℕ) : Prop where
  pos : 0 < c
  test : passes κ r
  box : ∀ (Λ : Finset Cubic) (k : (Λ × Λ) → ℝ), (∀ e, 0 ≤ k e) →
    (∀ e, k e ≤ cubicK κ e.1.val e.2.val) → ∀ (h : ℝ), 0 ≤ h →
    Control (weaken (boxNet h (cubicK κ) Λ) k) c
  torus : ∀ {t a b : ℕ} [NeZero t] [NeZero a] [NeZero b], 2*(r+2) < t →
    2*(r+2) < a → 2*(r+2) < b → ∀ (w : Plane a b) (k : Edge t a b → ℝ),
    (∀ e, 0 ≤ k e) → (∀ e, k e ≤ κ) → ∀ (h : ℝ), 0 ≤ h →
    Control (weaken (lattice t w κ h) k) c

variable {κ c h : ℝ} {r : ℕ}

theorem certify (r : ℕ) : ∃ c : ℝ, ∀ κ : ℝ, 0 ≤ κ → passes κ r → Certificate κ c r := by
  obtain ⟨d,hd,hu⟩ := bridge (r+1)
  refine ⟨d,?_⟩
  intro K hk ht
  refine ⟨hd,ht,?_,?_⟩
  · intro Λ k hn hw H hp
    exact hu _ _ (fun _ => rfl) (free K Λ).growth (free_contract hk ht Λ) k hn hw H hp
  intro t a b _ _ _ h₁ h₂ h₃ w k hn hw H hp
  let P := periodic K w (show 2 < t by omega) (show 2 < a by omega) (show 2 < b by omega)
  have he : P.clear (r+2) := periodic_clear K w h₁ h₂ h₃ (by omega) (by omega) (by omega)
  have hl := shell_contract hk (fun _ => rfl) (fun _ => hk) P.growth (P.decode he) ht
  exact hu _ _ (fun _ => rfl) P.growth hl k hn hw H hp

theorem finite_iff (hk : 0 ≤ κ) :
    Summable (two κ 0) ↔ ∃ r c, Certificate κ c r := by
  rw [criterion hk]
  constructor
  · rintro ⟨R,hR⟩
    obtain ⟨d,hd⟩ := certify R
    exact ⟨R,d,hd _ hk hR⟩
  rintro ⟨R,d,H⟩
  exact ⟨R,H.test⟩

theorem explicit_range (hk : 0 ≤ κ) (hu : 5*tanh κ < 1) :
    ∃ r c, Certificate κ c r := (finite_iff hk).mp (susceptibility_bound hk hu).1

theorem Certificate.free_control (C : Certificate κ c r) (hk : 0 ≤ κ)
    (hh : 0 ≤ h) (Λ : Finset Cubic) : Control (boxNet h (cubicK κ) Λ) c :=
  C.box Λ _ (fun e => cubic_pos hk e.1.val e.2.val) (fun _ => le_rfl) h hh

theorem Certificate.periodic_control (C : Certificate κ c r) (hk : 0 ≤ κ) (hh : 0 ≤ h)
    {t a b : ℕ} [NeZero t] [NeZero a] [NeZero b] (ht : 2*(r+2) < t)
    (ha : 2*(r+2) < a) (hb : 2*(r+2) < b) (w : Plane a b) :
    Control (lattice t w κ h) c :=
  C.torus ht ha hb w (fun _ => κ) (fun _ => hk) (fun _ => le_rfl) h hh

end FieldParity.Local.Zero
#print axioms FieldParity.Local.Zero.certify
#print axioms FieldParity.Local.Zero.finite_iff
#print axioms FieldParity.Local.Zero.explicit_range
#print axioms FieldParity.Local.Zero.Certificate.free_control
#print axioms FieldParity.Local.Zero.Certificate.periodic_control
