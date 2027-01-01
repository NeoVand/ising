import SlabUniformWindow
import CloseLift

/-! Moments on an induced patch after deleting all the bonds through its wall. -/
noncomputable section
namespace FieldParity.Local.Zero
open Finset IsingCover Real Filter Topology IsingWind.Flat TilePressure
open FieldGlue.Close
open scoped Classical

variable {V W E : Type} [Fintype V] [Fintype W] [Fintype E]
variable [DecidableEq V] [DecidableEq E] [DecidableEq W]
variable {G : Graph V E} {e : W ↪ V} {k : W → W → ℝ} {h : ℝ}

theorem patch_avg (P : Patch G e k) (hh : ∀ v, G.h v = h) (A : Finset W) :
    avg (net h k) A = avg (off G (wall G e)) (A.map e) := by
  let F := net h k
  let H := off G (wall G e)
  have ht (s : Spin W) (t : Spin V) :
      F.weight (t ∘ e) * H.weight (splice e s t) = F.weight s * H.weight t := by
    simpa only [F,H,map_empty,trim_empty] using (P.exchange hh ∅ ∅ s t).symm
  have hm (t : Spin V) : monomial (A.map e) t = monomial A (t ∘ e) :=
    prod_map A e (fun v => spin (t v))
  unfold avg
  rw [div_eq_div_iff F.Z_pos.ne' H.Z_pos.ne',mul_comm (spinSum H _)]
  let f := fun z : Spin W × Spin V => F.weight z.1 * monomial A z.1 * H.weight z.2
  calc
    _ = ∑ z, f z := by
      rw [Fintype.sum_prod_type]
      simp only [f,spinSum,Graph.Z,F,H,sum_mul,mul_sum]
      exact sum_comm
    _ = ∑ z, f (FieldParity.Local.swap e z) :=
      (Equiv.sum_comp (FieldParity.Local.swap e) f).symm
    _ = ∑ z : Spin W × Spin V, F.weight z.1 * (H.weight z.2 * monomial (A.map e) z.2) := by
      apply sum_congr rfl
      rintro ⟨s,t⟩ _
      simp only [f,FieldParity.Local.swap,Equiv.coe_fn_mk,hm]
      rw [mul_right_comm,ht,mul_assoc]
    _ = _ := by
      rw [Fintype.sum_prod_type]
      simp only [spinSum,Graph.Z,F,H,sum_mul,mul_sum]
      exact sum_comm

omit [Fintype V] [DecidableEq E] [DecidableEq W] in
theorem patch_apart (A : Finset W) {p : V → ℤ} {d : ℕ}
    (hs : Height G p) (hz : ∀ v, v ∉ Set.range e → p v = 0)
    (hd : ∀ u ∈ A, (d:ℤ)+1 ≤ p (e u)) :
    ∀ i ∈ wall G e, Apart G (A.map e) (foot G i) d := by
  intro i hi v hv y hy
  obtain ⟨u,hu,rfl⟩ := mem_map.mp hy
  have hm := hd u hu
  obtain ⟨h₁,h₂⟩ := wall_lo hs hz hi
  refine ⟨p,hs,?_⟩
  unfold foot at hv
  split at hv
  · contradiction
  simp only [mem_insert,mem_singleton] at hv
  rcases hv with rfl|rfl <;> omega

theorem patch_compare (P : Patch G e k) (hh : ∀ v, G.h v = h)
    (A : Finset W) {d : ℕ} {δ : ℝ}
    (step : ∀ S T : Finset E, (∀ i ∈ T, Apart G (A.map e) (foot G i) d) →
      0 ≤ avg (onSet G (S ∪ T)) (A.map e) - avg (onSet G S) (A.map e) ∧
      avg (onSet G (S ∪ T)) (A.map e) - avg (onSet G S) (A.map e) ≤ T.card * δ)
    {p : V → ℤ} (hs : Height G p) (hz : ∀ v, v ∉ Set.range e → p v = 0)
    (hd : ∀ u ∈ A, (d:ℤ)+1 ≤ p (e u)) :
    0 ≤ avg G (A.map e) - avg (net h k) A ∧
    avg G (A.map e) - avg (net h k) A ≤ (wall G e).card * δ := by
  have ht := step (univ \ wall G e) (wall G e) (patch_apart A hs hz hd)
  have he : univ \ wall G e ∪ wall G e = univ := by ext; simp
  rw [patch_avg P hh]
  rwa [he,all_on] at ht

end FieldParity.Local.Zero
#print axioms FieldParity.Local.Zero.patch_avg
#print axioms FieldParity.Local.Zero.patch_compare

