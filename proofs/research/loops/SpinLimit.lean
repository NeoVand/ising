import SpinStack
import SpinPerron
open Finset IsingBand Filter Topology
noncomputable section
namespace Spin

/-! # Passing from discrete slabs to the infinite stationary cylinder

For every finite layer graph of degree at most four, the positive transfer
matrix has a positive eigenvector v whose normalized transition has the
same uniform operator bounds as the finite slabs. -/

variable {T : Type} [Fintype T] [DecidableEq T]

def matrix (P : Plane T) (u z : ℝ) := wt P.toNet single u z

omit [Fintype T] in
theorem matrix_pos (P : Plane T) {u z : ℝ} (hu : 0 ≤ u) (hz : 0 < z)
    (x y : Finset T) : 0 < matrix P u z x y := by
  unfold matrix wt
  refine mul_pos (by positivity) (prod_pos fun i _ => ?_)
  have h : 0 ≤ single i x := by unfold single hit; split <;> norm_num
  exact add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hu h)

/-- Exact gluing realizes the powers of the one-step matrix as graph
partition functions. An algebraic equality for all lengths, including
before taking any perturbative bounds. -/
theorem realize (P : Plane T) (u z : ℝ) (n : ℕ) :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (D : Stack V T),
      part D.net D.g u z = walk (matrix P u z) (n+1) := by
  induction n with
  | zero =>
    refine ⟨T, inferInstance, inferInstance, initial P, ?_⟩
    funext x
    change (∑ y, matrix P u z x y) = ∑ y, matrix P u z x y * 1
    simp
  | succ k ih =>
    obtain ⟨V, fin, dec, D, he⟩ := ih
    refine ⟨T ⊕ V, inferInstance, inferInstance, attachStack P D, ?_⟩
    funext x
    rw [part_glue, he]
    rfl

def read (W : Finset T → Finset T → ℝ) (v : Fn T) (A : Idx T) (x : Finset T) :=
  ∑ y, hit A.1 y * kernel W v x y

def transition (W : Finset T → Finset T → ℝ) (v : Fn T) := op (read W v)

theorem finite_transition (P : Plane T) (u z : ℝ) (n : ℕ) :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (D : Stack V T),
      transition (matrix P u z) (walk (matrix P u z) (n+1)) = transfer D.toSlab u z := by
  obtain ⟨V, fin, dec, D, he⟩ := realize P u z n
  refine ⟨T ⊕ V, inferInstance, inferInstance, attachStack P D, ?_⟩
  unfold transition transfer
  apply congrArg op
  funext A x
  have hm := congrFun (law_moment (attachStack P D).toSlab u z A.1) x
  rw [← hm, law_glue, part_glue, he]
  rfl

omit [Fintype T] in
theorem coef_limit {f : ℕ → Fn T} {h : Fn T}
    (hf : ∀ x, Tendsto (fun n => f n x) atTop (𝓝 (h x))) (A : Finset T) :
    Tendsto (fun n => coef (f n) A) atTop (𝓝 (coef h A)) := by
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    simp only [coef_rec (f _) A, coef_rec h A]
    apply (hf A).sub
    refine tendsto_finsetSum _ fun B hB => ih B ?_
    exact Finset.ssubset_iff_subset_ne.mpr ⟨mem_powerset.mp (mem_erase.mp hB).2,
      (mem_erase.mp hB).1⟩

theorem pack_limit {f : ℕ → Fn T} {h : Fn T}
    (hf : ∀ x, Tendsto (fun n => f n x) atTop (𝓝 (h x))) :
    Tendsto (fun n => pack (f n)) atTop (𝓝 (pack h)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have ht (A : Finset T) :
      Tendsto (fun n => |coef (f n - h) A| * cost A) atTop (𝓝 0) := by
    simp only [coef_sub, Pi.sub_apply]
    simpa only [sub_self, abs_zero, zero_mul] using
      ((coef_limit hf A).sub_const (coef h A)).abs.mul_const (cost A)
  have hh : Tendsto (fun n => size (f n - h)) atTop (𝓝 0) := by
    simpa only [size, sum_const_zero] using tendsto_finsetSum univ (fun A _ => ht A)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hh
    (fun _ => norm_nonneg _)
  intro n
  change ‖pack (f n) - pack h‖ ≤ size (f n - h)
  rw [← map_sub]
  exact pack_bound _

theorem op_limit {F : ℕ → Idx T → Fn T} {G : Idx T → Fn T}
    (hf : ∀ i x, Tendsto (fun n => F n i x) atTop (𝓝 (G i x))) (x : Space T) :
    Tendsto (fun n => op (F n) x) atTop (𝓝 (op G x)) := by
  simp only [op_apply]
  exact tendsto_finsetSum _ fun i _ =>
    ((pack_limit (hf i)).const_smul _).const_smul _

theorem cylinder_transfer (P : Plane T) {p u z : ℝ} (hr : Regime p u z) :
    ∃ (v : Fn T) (lam : ℝ),
      (∀ x, 0 < v x) ∧ v ∅ = 1 ∧ 0 < lam ∧
      (∀ x, evolve (matrix P u z) v x = lam * v x) ∧
      (∀ x y, Tendsto (fun n => kernel (matrix P u z) (walk (matrix P u z) n) x y)
        atTop (𝓝 (kernel (matrix P u z) v x y))) ∧
      Perturbs (transition (matrix P u z) v) (proj T p) (lead p u z) (err p u z) := by
  let W := matrix P u z
  obtain ⟨H⟩ := comparable ∅ (matrix_pos P hr.interaction.le hr.occupied)
  obtain ⟨v,hv,hv0,he,ha⟩ := perron H ∅
  have hk := kernel_limit H ∅ hv ha
  refine ⟨v, evolve W v ∅, hv, hv0, evolve_pos H hv _, he, hk,
    by unfold err; positivity, proj_idem _, proj_contract hr.nonneg hr.prob, ?_⟩
  intro x
  have hf (i : Idx T) (t : Finset T) : Tendsto
      (fun n => read W (walk W n) i t) atTop (𝓝 (read W v i t)) :=
    tendsto_finsetSum _ fun j _ => (hk t j).const_mul _
  have hop := (op_limit (F := fun n => read W (walk W n)) hf x).comp
    (tendsto_add_atTop_nat 1)
  apply le_of_tendsto (hop.sub_const (lead p u z • proj T p x)).norm
  refine .of_forall fun n => ?_
  change ‖transition (matrix P u z) (walk (matrix P u z) (n+1)) x -
    lead p u z • proj T p x‖ ≤ _
  obtain ⟨V,fin,dec,D,hD⟩ := finite_transition P u z n
  rw [hD]
  exact (slab_perturbation D.toSlab hr).approx x

end Spin

#print axioms Spin.matrix_pos
#print axioms Spin.realize
#print axioms Spin.finite_transition
#print axioms Spin.coef_limit
#print axioms Spin.pack_limit
#print axioms Spin.op_limit
#print axioms Spin.cylinder_transfer
