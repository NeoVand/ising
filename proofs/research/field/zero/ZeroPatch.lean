import ZeroSimon
import CloseDetach
noncomputable section
namespace FieldParity.Local.Zero
open Finset IsingCover Real Filter Topology IsingWind.Flat
open scoped Classical
variable {V E : Type} [DecidableEq V]

open FieldGlue.Close
variable {W : Type} [Fintype V] [Fintype W] [Fintype E] [DecidableEq E] [DecidableEq W]
  {G : Graph V E} {e : W ↪ V} {k : W → W → ℝ}

theorem inner_factor (P : Patch G e k) (hh : ∀ v, G.h v = 0) (t : Spin V) :
    (onSet G (inner G e)).weight t = (net 0 k).weight (t ∘ e) := by
  have he := P.interior 0 t ∅
  rw [map_empty,trim_empty,trim_empty] at he
  rw [Graph.weight,Graph.weight]
  have ht : ∏ i, interaction ((onSet G (inner G e)).K i) (t (G.src i)) (t (G.dst i)) =
      ∏ i ∈ inner G e, FieldGlue.Close.term G t i := by
    rw [← prod_subset (subset_univ (inner G e))]
    · exact prod_congr rfl fun i hi => by simp [FieldGlue.Close.term,onSet,hi]
    intro i _ hi
    simp [onSet,hi,interaction]
  change (∏ v, field (G.h v) (t v)) * _ = _
  simpa only [onSet,hh,net,FieldGlue.Close.term,field,zero_mul,exp_zero,prod_const_one,one_mul]
    using ht.trans he

theorem inner_avg (P : Patch G e k) (hh : ∀ v, G.h v = 0) (x y : W) :
    avg (onSet G (inner G e)) (pair (e x) (e y)) = avg (net 0 k) (pair x y) := by
  let H := onSet G (inner G e)
  let F := net 0 k
  have ht (s : Spin W) (t : Spin V) :
      F.weight (t ∘ e) * H.weight (splice e s t) = F.weight s * H.weight t := by
    have hs : splice e s t ∘ e = s := by funext v; simp
    simp only [H,F,inner_factor P hh,hs,mul_comm]
  have hm (t : Spin V) :
      monomial (pair (e x) (e y)) t = monomial (pair x y) (t ∘ e) := by
    rw [Suscept.pair_eval,Suscept.pair_eval]
    rfl
  symm
  unfold avg
  rw [div_eq_div_iff F.Z_pos.ne' H.Z_pos.ne',mul_comm (spinSum H _)]
  let f := fun z : Spin W × Spin V => F.weight z.1 * monomial (pair x y) z.1 * H.weight z.2
  calc
    _ = ∑ z, f z := by
      rw [Fintype.sum_prod_type]
      simp only [f,spinSum,Graph.Z,F,H,sum_mul,mul_sum]
      exact sum_comm
    _ = ∑ z, f (FieldParity.Local.swap e z) := (Equiv.sum_comp (FieldParity.Local.swap e) f).symm
    _ = ∑ z : Spin W × Spin V, F.weight z.1 * (H.weight z.2 * monomial (pair (e x) (e y)) z.2) := by
      apply sum_congr rfl
      rintro ⟨s,t⟩ _
      simp only [f,FieldParity.Local.swap,Equiv.coe_fn_mk,hm]
      rw [mul_right_comm,ht,mul_assoc]
    _ = _ := by
      rw [Fintype.sum_prod_type]
      simp only [spinSum,Graph.Z,F,H,sum_mul,mul_sum]
      exact sum_comm

end FieldParity.Local.Zero
#print axioms FieldParity.Local.Zero.inner_factor
#print axioms FieldParity.Local.Zero.inner_avg
