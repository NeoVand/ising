import CostWinding
import CostMix

/-!
# Winding support lemma on the periodic graphs

The two analytic hypotheses in Analytic concern general separated
patches and the finite Ising covariance on small distances, respectively.
Both conclusions are exponential bounds for events in the original
bond probability space, with quantification over all selected supports.
-/

open IsingCover IsingCover.Periodic Metric Filter TopologicalSpace IsingTower
open scoped Classical
noncomputable section
namespace IsingCost

variable {A B T J H : Type*} [NormedAddCommGroup A] [AddCommGroup B] [MetricSpace T]
  [AddCommGroup H] {Λ : AddSubgroup A} {D : Deck Λ T H} {P : Λ → Prop}

/-- A sequence of scaled embeddings of lattice quotient graphs. -/
structure Mesh (D : Deck Λ T H) (Γ : ℕ → AddSubgroup B) (d : J → B) where
  ι : ℕ → B →+ A
  z : ∀ n, B ⧸ Γ n → T
  cohere : ∀ n x, z n (proj (Γ n) x) = D.Q.π (ι n x)
  small : ∀ δ > 0, ∀ᶠ n in atTop, ∀ i, ‖ι n (d i)‖ ≤ δ

namespace Mesh

variable {Γ : ℕ → AddSubgroup B} {d : J → B} (M : Mesh D Γ d) (K : J → ℝ) (h : ℝ)

def Event (P : Λ → Prop) (U : NonemptyCompacts T → Prop) (n : ℕ)
    (ω : Mask ((B ⧸ Γ n) × J)) := ∃ S, D.Selected (M.ι n) d P ω S ∧ U S

def Fine (P : Λ → Prop) (U : NonemptyCompacts T → Prop) (n : ℕ)
    (ω : Mask ((B ⧸ Γ n) × J)) (S : NonemptyCompacts T) :=
  (∀ i, ‖M.ι n (d i)‖ ≤ D.m/4) ∧ D.Selected (M.ι n) d P ω S ∧ U S

abbrev graphs (Γ : ℕ → AddSubgroup B) (d : J → B) (K : J → ℝ) (h : ℝ) :=
  fun n => lattice (Γ n) d K h

theorem tiny : ∀ δ > 0, ∀ᶠ n in atTop, Tiny (graphs Γ d K h n) (M.z n) δ := by
  intro δ hd
  filter_upwards [M.small _ hd] with n hn
  rintro ⟨v,i⟩
  change dist (M.z n v) (M.z n (v+proj (Γ n) (d i))) ≤ δ
  let x := rep (Γ n) v
  have hx : proj (Γ n) x = v := proj_rep _ _
  have he := D.Q.short (M.ι n x) (M.ι n (x+d i))
  rw [← M.cohere,← M.cohere,map_add,hx] at he
  exact he.trans (by simpa [map_add] using hn i)

variable {U : NonemptyCompacts T → Prop}

theorem fine_observed : ∀ n ω S, M.Fine P U n ω S →
    Observed (graphs Γ d K h n) (M.z n) (D.m/4) ω S :=
  fun n _ _ hs => hs.2.1.observed K h (M.cohere n) hs.1

theorem from_fine {S : NonemptyCompacts T} (hs : Approached (M.Fine P U) S) :
    D.Limit B J S P := by
  intro ε he
  obtain ⟨n,⟨ω,R,hR,hd⟩,ht⟩ :=
    frequently_iff_forall_eventually_exists_and.mp (hs ε he) (M.small ε he)
  obtain ⟨σ,t,hw,hne,hp,hv⟩ := hR.2.1.near hd
  exact ⟨Γ n,M.ι n,d,σ,t,hw,hne,hp,ht,hv⟩

theorem limit_arm {S : NonemptyCompacts T} (hs : Approached (M.Fine P U) S) :
    HasArm (S : Set T) (D.m/4/2) :=
  approached_arm _ _ (by linarith [D.pos]) (M.tiny 0 0) (M.fine_observed 0 0) hs

variable [∀ n, Fintype (B ⧸ Γ n)] [Fintype J] [∀ n, DecidableEq (B ⧸ Γ n)] [DecidableEq J]
  [CompactSpace T] {a b L : ℝ}

theorem global (hi : Analytic (graphs Γ d K h) M.z a)
    (hl : ∀ S, Approached (M.Fine P U) S → ∃ c > b,
      LocalRate (graphs Γ d K h) M.z (S : Set T) (D.m/4/2) c) :
    ∃ c > b, ∀ᶠ n in atTop, (graphs Γ d K h n).prob (M.Event P U n) ≤ scale c n := by
  obtain ⟨c,hc,hh⟩ := compact_rate _ _ (by linarith [D.pos]) hi.ferromagnetic
    (M.fine_observed K h) hl
  refine ⟨c,hc,?_⟩
  filter_upwards [hh,M.small (D.m/4) (by linarith [D.pos]),hi.ferromagnetic] with n hn ht hk
  refine le_trans ((graphs Γ d K h n).prob_mono hk ?_) hn
  rintro ω ⟨S,hS⟩
  exact ⟨S,ht,hS⟩

variable [Fintype H] {k : ℕ}

/-- Every exponent below the prescribed minimum is an eventual upper
bound. No differentiability, strict convexity, or L < 2m is needed. -/
theorem upper (hi : Analytic (graphs Γ d K h) M.z a)
    (hk : Fintype.card H ≤ 2^k) (hm : ∀ t, P t → L ≤ ‖(t:A)‖) (hb : b < L) :
    ∀ᶠ n in atTop, (graphs Γ d K h n).prob (M.Event P (fun _ => True) n) ≤ scale b n := by
  have hl (S : NonemptyCompacts T) (hs : Approached (M.Fine P (fun _ => True)) S) :
      ∃ c > b, LocalRate (graphs Γ d K h) M.z (S : Set T) (D.m/4/2) c := by
    have hr : 0 < D.m/4/2 := by linarith [D.pos]
    by_cases hn : Nonempty (Nets (S : Set T))
    · obtain ⟨c,hc,hc'⟩ := exists_between hb
      exact ⟨c,hc,local_cost _ _ (hi.plans (M.tiny K h) _ _) (M.from_fine hs) hn.some
        S.isCompact hr hi.radius (M.limit_arm hs) hk hm c hc'⟩
    exact ⟨L,hb,packing_bound _ _ hr hi.radius (hi.pack (M.tiny K h) _) hn L⟩
  obtain ⟨c,hc,he⟩ := M.global K h hi hl
  filter_upwards [he] with n hn
  exact hn.trans (scale_anti hc.le n)

variable [ProperSpace A] [NormedSpace ℝ A] [StrictConvexSpace ℝ A]

/-- Fixed positive gain away from all minimizing loops. The distance
condition is two-sided. No gain is assumed for any winding event. -/
theorem strict (hi : Analytic (graphs Γ d K h) M.z a)
    (hk : Fintype.card H ≤ 2^k) (hm : ∀ t, P t → L ≤ ‖(t:A)‖)
    (hL : L < 2*D.m) {δ : ℝ} (hd : 0 < δ) :
    ∃ η > 0, ∀ᶠ n in atTop, (graphs Γ d K h n).prob
      (M.Event P (fun S => D.Away (S : Set T) P L δ) n) ≤ scale (L+η) n := by
  let U := fun S : NonemptyCompacts T => D.Away (S : Set T) P L δ
  let ρ := min (min (δ/30) (D.m/8)) ((2*D.m-L)/40)
  have hp := D.pos
  have hr : 0 < D.m/4/2 := by positivity
  have hρ : 0 < ρ := by unfold ρ; have := sub_pos.mpr hL; positivity
  have h₁ : ρ ≤ δ/30 := min_le_of_left_le (min_le_left _ _)
  have h₂ : ρ ≤ D.m/8 := min_le_of_left_le (min_le_right _ _)
  have h₃ : ρ ≤ (2*D.m-L)/40 := min_le_right _ _
  have hl (S : NonemptyCompacts T) (hs : Approached (M.Fine P U) S) :
      ∃ c > L, LocalRate (graphs Γ d K h) M.z (S : Set T) (D.m/4/2) c := by
    by_cases hn : Nonempty (Nets (S : Set T))
    · obtain ⟨n,ω,R,hR,hRS⟩ := (hs (δ/2) (by positivity)).exists
      have ha := Deck.away_limit (show D.Away (R : Set T) P L δ from hR.2.2) hRS
      have hs' := M.from_fine hs
      have hprot := hs'.protrudes hρ (by linarith) (by linarith) ha
      have har := M.limit_arm hs
      have har' : HasArm (S : Set T) ρ := by
        intro x hx
        obtain ⟨V,hv,hc,hx',y,hy,hxy⟩ := har x hx
        exact ⟨V,hv,hc,hx',y,hy,by linarith⟩
      obtain ⟨η,hη,hg⟩ := local_strict (B:=B) (J:=J) (D:=D) (graphs Γ d K h) M.z
        hr hρ hi.radius hk hm hL
      exact ⟨L+η,by linarith,hg _ hs' hn.some S.isCompact har har' hprot (hi.plans (M.tiny K h) _ _)⟩
    exact ⟨L+1,by linarith,packing_bound _ _ hr hi.radius (hi.pack (M.tiny K h) _) hn _⟩
  obtain ⟨c,hc,he⟩ := M.global K h hi hl
  exact ⟨c-L,by linarith,by rwa [add_sub_cancel]⟩

end Mesh
end IsingCost

#print axioms IsingCost.Mesh.tiny
#print axioms IsingCost.Mesh.fine_observed
#print axioms IsingCost.Mesh.from_fine
#print axioms IsingCost.Mesh.limit_arm
#print axioms IsingCost.Mesh.global
#print axioms IsingCost.Mesh.upper
#print axioms IsingCost.Mesh.strict
