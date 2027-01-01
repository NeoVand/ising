import RenewTransGreedy
import ZeroDiscount

/-! The actual finite-graph log partition function has increasing
differences in arbitrary nonnegative local field increments. -/
noncomputable section
namespace FieldParity.Local.Zero
open Finset IsingCover Real Filter Topology IsingWind.Flat TilePressure
open scoped Classical
variable {κ h b : ℝ}
variable {V E : Type} [DecidableEq V]

variable (G : Graph V E) (d : V → ℝ)

theorem raise_one {T : Finset V} {x : V} (hx : x ∉ T) :
    raised (raised G d T) d {x} = raised G d (insert x T) := by
  have he : (fun v => (raised G d T).h v + if v ∈ ({x}:Finset V) then d v else 0) =
      (fun v => G.h v + if v ∈ insert x T then d v else 0) := by
    funext v
    by_cases hv : v = x
    · subst v
      simp [raised,hx]
    simp [raised,hv]
  exact congrArg (fun f => profile G f) he

variable [Fintype V] [Fintype E]

theorem raised_log_rising (hk : ∀ e, 0 ≤ G.K e) (hh : ∀ v, 0 ≤ G.h v)
    (hd : ∀ v, 0 ≤ d v) :
    rising (fun U => log (raised G d U).Z) := by
  intro S T hs x hx
  have hp (v : V) : 0 ≤ (raised G d S).h v :=
    add_nonneg (hh v) (ite_nonneg (hd v) le_rfl)
  have hu (v : V) : (raised G d S).h v ≤ (raised G d T).h v := by
    by_cases hv : v ∈ S
    · simp [raised,hv,hs hv]
    simp only [raised,ite_eq_right hv,add_zero]
    exact le_add_of_nonneg_right (ite_nonneg (hd v) le_rfl)
  have ha (A : Finset V) : avg (raised G d S) A ≤ avg (raised G d T) A :=
    profile_mono (raised G d S) hk hp _ hu A
  have hz (F : Graph V E) : spinSum F ∅ = F.Z := by simp [spinSum,monomial,Graph.Z]
  have h := normalized_field (raised G d T) (raised G d S) hk hp ha
    d d hd (fun _ => le_rfl) {x} ∅
  rw [hz,hz,raise_one G d (show x ∉ S from fun h => hx (hs h)),raise_one G d hx] at h
  have hl := log_le_log (div_pos (Graph.Z_pos _) (Graph.Z_pos _)) h
  rw [log_div (Graph.Z_pos _).ne' (Graph.Z_pos _).ne',
    log_div (Graph.Z_pos _).ne' (Graph.Z_pos _).ne'] at hl
  exact hl

omit [Fintype E] in
theorem exterior_eq_raised (h : V → ℝ) (D : Finset V) :
    exterior G h D = raised G (fun v => h v - G.h v) (univ \ D) := by
  have he : (fun v => if v ∈ D then G.h v else h v) =
      (fun v => G.h v + if v ∈ (univ \ D) then h v - G.h v else 0) := by
    funext v
    by_cases hv : v ∈ D <;> simp [hv]
  exact congrArg (profile G) he

end FieldParity.Local.Zero
#print axioms FieldParity.Local.Zero.raised_log_rising
#print axioms FieldParity.Local.Zero.exterior_eq_raised
