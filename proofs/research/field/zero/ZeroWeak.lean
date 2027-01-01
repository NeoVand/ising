import ZeroScale
import ZeroField
import CloseWeaken
noncomputable section
namespace FieldParity.Local.Zero
open Finset IsingCover Real Filter Topology IsingWind.Flat
open scoped Classical
variable {V E : Type} [DecidableEq V]

variable [Fintype V] [Fintype E] [DecidableEq E]
variable (G : Graph V E) (k : E → ℝ) {B : Net V} {R n : ℕ} {a h : ℝ}

omit [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] in
theorem thin (hk : ∀ i, 0 ≤ k i) (hs : ∀ i, k i ≤ G.K i) (hg : Growth G B) :
    Growth (liftH (weaken G k) h) B := by
  refine ⟨hg.nested,hg.add,?_⟩
  intro r
  have c := hg.chart r
  refine ⟨c.self,c.flip,c.cap,c.fan,?_⟩
  intro x y z hy hz
  obtain ⟨i,hi,hu⟩ := hz
  exact c.step x y z hy ⟨i,ne_of_gt ((lt_of_le_of_ne (hk i) (Ne.symm hi)).trans_le (hs i)),hu⟩

theorem attenuate (hk : ∀ i, 0 ≤ k i) (hs : ∀ i, k i ≤ G.K i)
    (hh : ∀ v, G.h v = 0) (hg : Growth G B) (ht : contraction G B R)
    (hp : 0 ≤ h) (ha : 0 < a) (hq : budget R * exp (-(n:ℝ)) ≤ a^2/2)
    (hm : budget R * tanh h ≤ a/2) (m : ℕ) {S : Finset V}
    (hf : Sparse (B (n*R)) S) (he : S.card = 2*m) :
    avg (liftH (weaken G k) h) S ≤ (a^2)^m := by
  have h₀ : ∀ i, 0 ≤ G.K i := fun i => (hk i).trans (hs i)
  have h₁ : ∀ v, 0 ≤ G.h v := fun v => (hh v).ge
  have hu (x : V) (J : Finset V) : row (weaken G k) J x ≤ row G J x :=
    sum_le_sum fun y _ => weaken_le G k hk hs h₁ _
  rw [←pow_mul,←he]
  apply sparse_field (weaken G k) hk hh hp ha _ _ S hf
  · exact fun x => (hu x _).trans ((outside_estimate G h₀ h₁ hg ht n x).trans hq)
  exact fun x => (mul_le_mul_of_nonneg_right
    ((hu x univ).trans (global_row G h₀ h₁ hg ht x)) (Suscept.tanh_nn hp)).trans hm

end FieldParity.Local.Zero
#print axioms FieldParity.Local.Zero.thin
#print axioms FieldParity.Local.Zero.attenuate
