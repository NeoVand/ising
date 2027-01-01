import WindFlat
import Mathlib.GroupTheory.Index

/-!
# Cubic lattice volumes and the actual period refinements

A finite quotient of the integer cubic lattice by nΔ has cardinality
[ℤ³ : Δ] n³. This derives the volume assumption and constructs the
finite types for the graph and Ising sums. The final refinement at
twice the starting lattice gives exactly the desired dyadic graph.
-/
open IsingCover.Periodic IsingCost Filter
open scoped Classical Topology
noncomputable section
namespace IsingWind.Flat

abbrev Cubic := Fin 3 → ℤ

def reduce (n : ℕ) : Cubic →+ (Fin 3 → ZMod n) where
  toFun u i := u i
  map_zero' := by ext; simp
  map_add' x y := by ext; simp

theorem reduce_onto (n : ℕ) : Function.Surjective (reduce n) := by
  intro y
  choose x hx using fun i => ZMod.intCast_surjective (y i)
  exact ⟨x,funext hx⟩

theorem reduce_kernel (n : ℕ) : (reduce n).ker = (times Cubic n).range := by
  ext y
  rw [AddMonoidHom.mem_ker,AddMonoidHom.mem_range]
  constructor
  · intro h
    have hv (i : Fin 3) : ∃ x : ℤ, y i = n*x :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd (y i) n).mp (congrFun h i)
    choose x hx using hv
    refine ⟨x,?_⟩
    ext i
    change (n • x) i = _
    rw [Pi.smul_apply,nsmul_eq_mul,← hx]
  rintro ⟨x,rfl⟩
  ext i
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd ((n • x) i) n).mpr
  rw [Pi.smul_apply,nsmul_eq_mul]
  exact dvd_mul_right _ _

theorem cubic_free : Free Cubic := by
  intro n hn x y he
  ext i
  have hi := congrFun he i
  change (n • x) i = (n • y) i at hi
  rw [Pi.smul_apply,Pi.smul_apply,nsmul_eq_mul,nsmul_eq_mul] at hi
  exact mul_left_cancel₀ (Int.natCast_ne_zero.mpr hn.ne') hi

theorem volume (Δ : AddSubgroup Cubic) (n : ℕ) :
    (family Δ n).index = Δ.index * size n ^ 3 := by
  have hp := size_pos n
  have : NeZero (size n) := ⟨hp.ne'⟩
  rw [family,AddSubgroup.index_map_of_injective _ (show Function.Injective (times Cubic (size n))
    from cubic_free _ hp),← reduce_kernel,AddSubgroup.index_eq_card (reduce _).ker,
    Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective _ (reduce_onto _)).toEquiv,
    Nat.card_eq_fintype_card,Fintype.card_fun,Fintype.card_fin,ZMod.card]

variable {Δ : AddSubgroup Cubic}

@[instance_reducible] def vertices (Δ : AddSubgroup Cubic) [Δ.FiniteIndex] (n : ℕ) :
    Fintype (Cubic ⧸ family Δ n) := by
  have hΔ : Δ.index ≠ 0 := AddSubgroup.FiniteIndex.index_ne_zero
  have hi : (family Δ n).FiniteIndex := by
    constructor
    rw [volume]
    exact mul_ne_zero hΔ (pow_ne_zero _ (size_pos n).ne')
  exact AddSubgroup.fintypeQuotientOfFiniteIndex

theorem counts [∀ n, Fintype (Cubic ⧸ family Δ n)] :
    ∀ᶠ n in atTop, (Fintype.card (Cubic ⧸ family Δ n):ℝ) = Δ.index * (n:ℝ)^3 := by
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  have he := volume Δ n
  rw [AddSubgroup.index_eq_card (family Δ n),Nat.card_eq_fintype_card,size_eq hn] at he
  exact_mod_cast he

theorem double_family (Δ : AddSubgroup Cubic) :
    ∀ᶠ n in atTop, family (Δ.map (times Cubic 2)) n = family Δ (2*n) := by
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  ext t
  rw [mem_family,mem_family,size_eq hn,size_eq (by omega : 0 < 2*n),Nat.mul_comm 2]
  constructor
  · rintro ⟨u,hu,rfl⟩
    obtain ⟨v,hv,rfl⟩ := AddSubgroup.mem_map.mp hu
    exact ⟨v,hv,by rw [mul_smul]; rfl⟩
  rintro ⟨u,hu,rfl⟩
  exact ⟨_,AddSubgroup.mem_map.mpr ⟨u,hu,rfl⟩,by rw [mul_smul]; rfl⟩

universe u
variable {A : Type u} [NormedAddCommGroup A] [NormedSpace ℝ A] {Λ : AddSubgroup A}
  [IsClosed (Λ : Set A)] [CompactSpace (A ⧸ Λ)] {J : Type*} [Fintype J]
  {C : Bulk Cubic} {d : J → Cubic} {K : J → ℝ} {h : ℝ} {v : Cubic}

theorem cubic_stage [Δ.FiniteIndex] [∀ n, Fintype (Cubic ⧸ family Δ n)]
    [∀ n, DecidableEq (Cubic ⧸ family Δ n)]
    (F : Embedding Δ Λ) (X : Cell Λ) (c : Character Λ)
    (hξ : ∀ x, C.ξ x = ‖F.φ x‖)
    (hi : LocalSpin (mesh F X c d) K h C)
    (hw : v ∈ Δ) (ho : c.bit (F.φ v) = true)
    (hmin : ∀ u ∈ Δ, c.bit (F.φ u) = true → C.ξ v ≤ C.ξ u) :
    Stage.{_,_,u,u,0} C d K h (family Δ) (family (next F c)) v := by
  have hp : 0 < Δ.index := Nat.pos_of_ne_zero AddSubgroup.FiniteIndex.index_ne_zero
  exact stage F X c hξ (by exact_mod_cast hp : 0 < (Δ.index:ℝ)) counts hi hw ho hmin

end IsingWind.Flat

#print axioms IsingWind.Flat.reduce_onto
#print axioms IsingWind.Flat.reduce_kernel
#print axioms IsingWind.Flat.cubic_free
#print axioms IsingWind.Flat.volume
#print axioms IsingWind.Flat.vertices
#print axioms IsingWind.Flat.counts
#print axioms IsingWind.Flat.double_family
#print axioms IsingWind.Flat.cubic_stage
