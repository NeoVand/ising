import LocalLimit
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
noncomputable section
namespace FieldParity.Local
open IsingCover IsingCover.Graph Finset Real Filter Topology
open scoped Classical
variable {U : Type} [DecidableEq U] (h : ℝ) (k : U → U → ℝ)

def extend (Λ : Finset U) (s : Spin Λ) (x : U) : Bool :=
  if hx : x ∈ Λ then s ⟨x,hx⟩ else false

@[simp] theorem extend_coe (Λ : Finset U) (s : Spin Λ) (x : Λ) :
    extend Λ s x.val = s x := by simp [extend]

theorem restrict_prod {A Λ : Finset U} (ha : A ⊆ Λ) (f : U → ℝ) :
    (∏ v ∈ A.subtype (· ∈ Λ), f v.val) = ∏ v ∈ A, f v := by
  apply prod_bij (fun v _ => v.val)
  · intro v hv
    rwa [mem_subtype] at hv
  · exact fun _ _ _ _ => Subtype.ext
  · intro v hv
    exact ⟨⟨v,ha hv⟩,by rwa [mem_subtype],rfl⟩
  · exact fun _ _ => rfl

theorem mono_mul (s : Spin U) (A B : Finset U) :
    monomial A s * monomial B s = monomial ((A \ B) ∪ (B \ A)) s := by
  have he : Disjoint (A \ B) (B \ A) := by
    rw [disjoint_left]
    exact fun x hx hy => (mem_sdiff.mp hx).2 (mem_sdiff.mp hy).1
  have hz : monomial (A ∩ B) s * monomial (A ∩ B) s = 1 := by
    unfold monomial
    rw [← prod_mul_distrib]
    apply prod_eq_one
    intro v _
    cases s v <;> norm_num [spin]
  have hu (S T : Finset U) : monomial S s = monomial (S \ T) s * monomial (S ∩ T) s :=
    (prod_inter_mul_prod_sdiff S T (fun i => spin (s i))).symm.trans (mul_comm _ _)
  rw [hu A B,hu B A,inter_comm B A,mul_mul_mul_comm,hz,mul_one]
  rw [monomial,monomial,monomial,prod_union he]

def weighted (f : Spin U → ℝ) (A Λ : Finset U) :=
  let G := boxNet h k Λ
  G.moment (fun s => f (extend Λ s) * monomial A (extend Λ s)) / G.Z

def Observable (f : Spin U → ℝ) := ∀ A,
  ∃ l : ℝ, Tendsto (weighted h k f A) atTop (𝓝 l)

theorem one_observable (hp : 0 ≤ h) (hk : ∀ u v, 0 ≤ k u v) :
    Observable h k (fun _ => 1) := by
  intro A
  refine ⟨_,(limit h k hp hk A).congr' ?_⟩
  filter_upwards [eventually_ge_atTop A] with Λ hl
  have hs : A ⊆ Λ := hl
  unfold weighted momentAt
  dsimp only
  rw [ite_eq_left hs,avg,spinSum,Graph.moment]
  congr 1
  apply sum_congr rfl
  intro s _
  rw [one_mul]
  have ht := restrict_prod hs (fun v => spin (extend Λ s v))
  simpa [monomial] using congrArg ((boxNet h k Λ).weight s * ·) ht

theorem extend_observable {f : Spin U → ℝ} (hf : Observable h k f)
    (c d : ℝ) (B : Finset U) :
    Observable h k (fun s => (c + d * monomial B s) * f s) := by
  intro A
  obtain ⟨a,ha⟩ := hf A
  obtain ⟨b,hb⟩ := hf ((B \ A) ∪ (A \ B))
  refine ⟨c*a + d*b,((ha.const_mul c).add (hb.const_mul d)).congr' ?_⟩
  filter_upwards with Λ
  simp only [weighted,Graph.moment,← mul_div_assoc,← add_div,mul_sum,← sum_add_distrib]
  congr 1
  apply sum_congr rfl
  intro s _
  rw [← mono_mul]
  ring

theorem prod_observable {ι : Type} (S : Finset ι) (F : ι → Spin U → ℝ)
    (he : ∀ i, ∃ c d B, ∀ s, F i s = c + d * monomial B s)
    {f : Spin U → ℝ} (hf : Observable h k f) :
    Observable h k (fun s => (∏ i ∈ S, F i s) * f s) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using hf
  | @insert i S hi ih =>
    obtain ⟨c,d,B,hb⟩ := he i
    simpa only [prod_insert hi,hb,mul_assoc] using extend_observable h k ih c d B

end FieldParity.Local
#print axioms FieldParity.Local.mono_mul
#print axioms FieldParity.Local.one_observable
#print axioms FieldParity.Local.extend_observable
#print axioms FieldParity.Local.prod_observable
