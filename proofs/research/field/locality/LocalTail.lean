import LocalFill
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
noncomputable section
namespace FieldParity.Local
open IsingCover IsingCover.Graph Finset Real
open scoped Classical
variable {V E : Type*} (G : Graph V E) (a : Config V E)

variable [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

/-- Relative bound, even when conditioning on an arbitrary event stable
under filling the selected component with positive even ghost edges. -/
theorem charging (hK : ∀ i, 0 ≤ G.K i) (hh : ∀ i, 0 ≤ G.h i)
    (x : V) (P Q : Config V E → Prop) (L : ℝ)
    (he : ∀ b, P b → Free G b (rep G b x))
    (hL : ∀ b, P b → L ≤ ∏ v ∈ block G b x, cosh (2 * G.h v))
    (hQ : ∀ b, P b → ∀ T, T ⊆ block G b x → Q (fill b T)) :
    (1 + L) * ∑ b ∈ univ.filter P, mass G b ≤ 2 * ∑ b ∈ univ.filter Q, mass G b := by
  let W := (univ.filter P).sigma fun b => (block G b x).powerset
  let f : (Σ _ : Config V E, Finset V) → Config V E := fun p => fill p.1 p.2
  let g : Config V E → (Σ _ : Config V E, Finset V) := fun b =>
    ⟨Sum.elim (fun v => if v ∈ block G b x then none else b (.inl v)) (fun e => b (.inr e)),
      (block G b x).filter (fun v => b (.inl v) ≠ none)⟩
  have hinv : ∀ p ∈ W, g (f p) = p := by
    rintro ⟨b,T⟩ hp
    obtain ⟨hb,hT⟩ := mem_sigma.mp hp
    obtain ⟨hu,hv⟩ := recover G b x (he b (mem_filter.mp hb).2) T (mem_powerset.mp hT)
    simp only [g,f,hv,hu]
  have hi : Set.InjOn f ↑W := by
    intro p hp q hq h
    exact (hinv p hp).symm.trans ((congrArg g h).trans (hinv q hq))
  have hs : W.image f ⊆ univ.filter Q := by
    intro b hb
    obtain ⟨⟨c,T⟩,hc,rfl⟩ := mem_image.mp hb
    obtain ⟨hc',hT⟩ := mem_sigma.mp hc
    exact mem_filter.mpr ⟨mem_univ _,hQ c (mem_filter.mp hc').2 _ (mem_powerset.mp hT)⟩
  calc
    _ ≤ 2 * ∑ p ∈ W, mass G (f p) := by
      unfold W
      rw [sum_sigma,mul_sum,mul_sum]
      apply sum_le_sum
      intro b hb
      have hp := (mem_filter.mp hb).2
      rw [show (∑ t ∈ (block G b x).powerset, mass G (f ⟨b,t⟩)) =
         ∑ t ∈ (block G b x).powerset, mass G (fill b t) from rfl,
         fiber G b x (he b hp),mul_comm (1 + L)]
      exact mul_le_mul_of_nonneg_left (by gcongr; exact hL b hp) (mass_nonneg G hK hh b)
    _ ≤ _ := by
      rw [← sum_image hi]
      exact mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg hs
        (fun b _ _ => mass_nonneg G hK hh b)) (by norm_num)

/-- A pair of prescribed spin insertions in the Hamiltonian. -/
def pinned (A B : Finset V) (b : Config V E) :=
  Parity G b (signs A B) ∧ Pass G b (untwisted E) (source B)

omit [Fintype V] [Fintype E] [DecidableEq E] in
theorem valid_of_fill (T : Finset V) {t : Spin V} (h : Valid G (fill a T) t) :
    Valid G a t := by
  rintro (v|e) he
  · apply h (.inl v)
    by_cases ht : v ∈ T <;> simp [fill,ht,he]
  · exact h (.inr e) he

omit [DecidableEq E] in
theorem pinned_fill (A B : Finset V) (x : V) (hx : Free G a (rep G a x))
    (ha : pinned G A B a) (T : Finset V) (hT : T ⊆ block G a x) :
    pinned G A B (fill a T) := by
  constructor
  · intro u
    rw [boundary_fill G a x hx T hT]
    exact ha.1 u
  · intro t ht
    rw [base_flux]
    simpa only [base_flux] using ha.2 t (valid_of_fill G a T ht)

theorem pinned_sum (A B : Finset V) :
    ∑ b ∈ univ.filter (pinned G A B), mass G b = spinSum G A * spinSum G B := by
  rw [separate,sieve G _ (show Char (signs A B) from (source_char A).mul (source_char B)) (source_char B),sum_filter]
  apply sum_congr rfl
  intro b _
  by_cases hb : pinned G A B b
  · rw [ite_eq_left hb,ite_eq_left (show _ ∧ _ from hb)]
  · unfold pinned at hb
    rw [ite_eq_right (show ¬ pinned G A B b from hb),ite_eq_right hb]

omit [DecidableEq E] in
theorem sum_bound (A : Finset V) : |spinSum G A| ≤ G.Z := by
  refine (abs_sum_le_sum_abs _ _).trans (le_of_eq (sum_congr rfl ?_))
  intro s _
  have hm : |monomial A s| = 1 := by
    unfold monomial
    rw [Finset.abs_prod]
    exact prod_eq_one (fun v _ => by cases s v <;> norm_num [spin])
  rw [abs_mul,hm,mul_one,abs_of_pos (G.weight_pos _)]

omit [DecidableEq E] [Fintype E] in
theorem product_floor {h : ℝ} (hp : 0 ≤ h) (hh : ∀ v, h ≤ G.h v)
    (x : V) {s : ℕ} (hs : s ≤ (block G a x).card) :
    cosh (2*h)^s ≤ ∏ v ∈ block G a x, cosh (2 * G.h v) := by
  refine (pow_le_pow_right₀ (one_le_cosh _) hs).trans ?_
  rw [← Finset.prod_const]
  apply Finset.prod_le_prod₀ (fun i _ => (cosh_pos _).le)
  intro i _
  exact cosh_strictMonoOn.monotoneOn (by rw [Set.mem_Ici]; linarith)
    (by rw [Set.mem_Ici]; linarith [hh i]) (by linarith [hh i])

def rare (A B : Finset V) (x : V) (s : ℕ) (b : Config V E) :=
  pinned G A B b ∧ Free G b (rep G b x) ∧ s ≤ (block G b x).card

/-- Uniform in both source sets. This is a bound relative to the inserted
spin sum itself, including when that sum vanishes. -/
theorem relative_tail (hK : ∀ i, 0 ≤ G.K i) {h : ℝ} (hp : 0 ≤ h) (hh : ∀ v, h ≤ G.h v)
    (A B : Finset V) (x : V) (s : ℕ) :
    (1 + cosh (2*h)^s) * ∑ b ∈ univ.filter (rare G A B x s), mass G b ≤
      2 * (spinSum G A * spinSum G B) := by
  rw [← pinned_sum]
  exact charging G hK (fun i => hp.trans (hh i)) x _ _ _ (fun _ hb => hb.2.1)
    (fun b hb => product_floor G b hp hh x hb.2.2)
    (fun b hb => pinned_fill G b A B x hb.2.1 hb.1)

/-- Uniform free-component size tail, in physical normalization. -/
theorem size_tail (hK : ∀ i, 0 ≤ G.K i) {h : ℝ} (hp : 0 ≤ h) (hh : ∀ v, h ≤ G.h v)
    (A B : Finset V) (x : V) (s : ℕ) :
    (∑ b ∈ univ.filter (rare G A B x s), mass G b) / G.Z^2 ≤
      2 / (1 + cosh (2*h)^s) := by
  have hz := G.Z_pos
  have ht := cosh_pos (2*h)
  rw [div_le_div_iff₀ (by positivity) (by positivity),mul_comm _ (1 + _)]
  refine (relative_tail G hK hp hh A B x s).trans ?_
  have hi := (le_abs_self (spinSum G A * spinSum G B)).trans
    (by rw [abs_mul,sq]; exact mul_le_mul (sum_bound G A) (sum_bound G B) (abs_nonneg _) hz.le :
      |spinSum G A * spinSum G B| ≤ G.Z^2)
  linarith

end FieldParity.Local
#print axioms FieldParity.Local.charging
#print axioms FieldParity.Local.pinned_fill
#print axioms FieldParity.Local.pinned_sum
#print axioms FieldParity.Local.relative_tail
#print axioms FieldParity.Local.size_tail
