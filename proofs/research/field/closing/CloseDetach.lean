import ClosePatch

/-! Exchange internal spins between a detached chart and a replica of
the local graph. All exterior weights cancel without choosing or
normalizing an outside spin law. -/
noncomputable section
namespace FieldGlue.Close
open Finset IsingCover FieldParity.Local Real
open scoped Classical
variable {V W E : Type} [Fintype V] [Fintype W] [Fintype E]
variable [DecidableEq V] [DecidableEq E] [DecidableEq W]
variable {G : Graph V E} {e : W ↪ V} {k : W → W → ℝ} {h : ℝ}

omit [Fintype V] in
theorem trim_empty (G : Graph V E) : trimmed G ∅ = G := by
  simp [trimmed,keep,all_on]

namespace Patch
variable (P : Patch G e k)
include P

theorem exchange (hh : ∀ v, G.h v = h) (D L : Finset W) (s : Spin W) (t : Spin V) :
    (trimmed (net h k) L).weight s * (trimmed (off G (wall G e)) (D.map e)).weight t =
    (trimmed (net h k) D).weight (t ∘ e) *
      (trimmed (off G (wall G e)) (L.map e)).weight (splice e s t) := by
  have hf (U : Finset W) (x : Spin W) :
      (trimmed (net h k) U).weight x =
        (∏ v, field h (x v)) * (∏ p, term (trimmed (net h k) U) x p) := rfl
  rw [detached,detached,hf,hf,P.interior h t,P.interior h (splice e s t),unchanged]
  have hst : splice e s t ∘ e = s := by ext; simp
  simp only [hh,hst,Function.comp_apply]
  rw [mul_mul_mul_comm,mul_mul_mul_comm (∏ v, field h (t (e v))),swap_field]
  ring

theorem exchange_Z (hh : ∀ v, G.h v = h) (D L : Finset W) :
    (trimmed (net h k) L).Z * (trimmed (off G (wall G e)) (D.map e)).Z =
    (trimmed (net h k) D).Z * (trimmed (off G (wall G e)) (L.map e)).Z := by
  let F := fun U R : Finset W => fun p : Spin W × Spin V =>
    (trimmed (net h k) R).weight p.1 *
      (trimmed (off G (wall G e)) (U.map e)).weight p.2
  have ht (U R) : (trimmed (net h k) R).Z * (trimmed (off G (wall G e)) (U.map e)).Z =
      ∑ p, F U R p := by
    simp only [Graph.Z,F,Fintype.sum_prod_type,sum_mul,mul_sum]
    exact sum_comm
  rw [ht,ht]
  exact Fintype.sum_equiv (FieldParity.Local.swap e) _ _ (fun p => P.exchange hh D L p.1 p.2)

theorem equality (hh : ∀ v, G.h v = h) (D : Finset W) :
    pot (off G (wall G e)) (D.map e) = pot (net h k) D := by
  have ht := P.exchange_Z hh D ∅
  rw [map_empty,trim_empty,trim_empty] at ht
  have hl := congrArg log ht
  rw [log_mul (Graph.Z_pos _).ne' (Graph.Z_pos _).ne',
    log_mul (Graph.Z_pos _).ne' (Graph.Z_pos _).ne'] at hl
  have hs : (∑ v ∈ D.map e, log (cosh ((off G (wall G e)).h v))) =
      ∑ v ∈ D, log (cosh ((net h k).h v)) := by
    rw [sum_map]
    apply sum_congr rfl
    exact fun v _ => congrArg (fun r => log (cosh r)) (hh (e v))
  unfold trimmed at hl
  rw [pot,pot,hs]
  linarith only [hl]

theorem estimate (hk : ∀ i, 0 ≤ G.K i) (hp : 0 ≤ h) (hh : ∀ v, G.h v = h)
    (D : Finset W) (ht : Disjoint (touch G (D.map e)) (wall G e)) {d : ℕ}
    (hd : ∀ i ∈ touch G (D.map e), ∀ j ∈ wall G e, Apart G (foot G i) (foot G j) d) :
    0 ≤ pot (net h k) D - pot G (D.map e) ∧
    pot (net h k) D - pot G (D.map e) ≤
      (touch G (D.map e)).card * ((wall G e).card * cost h d) := by
  rw [← P.equality hh]
  exact wall_bound G hk hp (fun v => (hh v).ge) _ _ ht hd

end Patch
end FieldGlue.Close
#print axioms FieldGlue.Close.trim_empty
#print axioms FieldGlue.Close.Patch.exchange
#print axioms FieldGlue.Close.Patch.exchange_Z
#print axioms FieldGlue.Close.Patch.equality
#print axioms FieldGlue.Close.Patch.estimate

