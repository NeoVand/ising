import SlabIsolate

/-! Slab estimates for the physical cubic lattice. -/
noncomputable section
namespace FieldParity.Local.Slabs
open IsingCover Finset Real Filter Topology
open scoped Classical
variable {κ h : ℝ}

variable {V E : Type} [DecidableEq V] [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E}

theorem log_remove (G : Graph V E) (D : Finset V) :
    log (onSet G (univ \ removed G D)).Z =
      log (∏ v ∈ D, cosh (G.h v)) + log (ConeMass.cutGraph G D).Z := by
  rw [normalize,log_mul (prod_pos (fun v _ => cosh_pos _)).ne' (Graph.Z_pos _).ne']

theorem delete_two (G : Graph V E) (hk : ∀ e, 0 ≤ G.K e)
    (hp : 0 ≤ h) (hh : ∀ v, h ≤ G.h v) (A B : Finset V) (hab : Disjoint A B)
    (d : E → E → ℕ)
    (hd : ∀ e ∈ removed G B, ∀ f ∈ removed G A, Apart G (foot G e) (foot G f) (d e f)) :
    ConeMass.tau G (A ∪ B) ≤ ConeMass.tau G A * ConeMass.tau G B *
      exp ((∑ e ∈ removed G A ∩ removed G B, G.K e) +
        ∑ e ∈ removed G B, ∑ f ∈ removed G A, cost h (d e f)) := by
  let X := removed G A
  let Y := removed G B
  let S := univ \ (X ∪ Y)
  have hm := (deletion G hk hp hh S (X\Y) (Y\X) (X∩Y)
    (disjoint_left.mpr (fun _ hy hx => (mem_sdiff.mp hy).2 (mem_sdiff.mp hx).1))
    d (fun e he f hf => hd e (mem_sdiff.mp he).1 f (mem_sdiff.mp hf).1)).2
  have hb : S ∪ (X \ Y) = univ \ Y := by unfold S; ext; simp; tauto
  have ha : S ∪ (Y \ X) = univ \ X := by unfold S; ext; simp; tauto
  have he : S ∪ (X\Y) ∪ (Y\X) ∪ (X∩Y) = univ := by unfold S; ext; simp; tauto
  have hu : X ∪ Y = removed G (A ∪ B) := by
    ext e
    simp [X,Y,removed,ConeMass.masked]
    tauto
  have hs : S = univ \ removed G (A ∪ B) := by rw [←hu]
  have hm' : (∑ e ∈ Y\X, ∑ f ∈ X\Y, cost h (d e f)) ≤
      ∑ e ∈ Y, ∑ f ∈ X, cost h (d e f) := by
    apply le_trans (sum_le_sum (s:=Y\X) (fun e _ =>
      sum_le_sum_of_subset_of_nonneg (show X\Y ⊆ X from sdiff_subset)
      (f:=fun f => cost h (d e f)) (fun f _ _ => (cost_pos _ _).le)))
    exact sum_le_sum_of_subset_of_nonneg sdiff_subset (fun _ _ _ =>
      sum_nonneg fun _ _ => (cost_pos _ _).le)
  rw [he,all_on,hb,ha,hs,log_remove,log_remove,log_remove,prod_union hab,
    log_mul (prod_pos (fun _ _ => cosh_pos _)).ne' (prod_pos (fun _ _ => cosh_pos _)).ne'] at hm
  have hv (D) : 0 < ConeMass.tau G D := by
    rw [ConeMass.tau,←ConeMass.cut_eq]
    exact div_pos (Graph.Z_pos _) G.Z_pos
  have hl (D) : log (ConeMass.tau G D) = log (ConeMass.cutGraph G D).Z - log G.Z := by
    rw [ConeMass.tau,←ConeMass.cut_eq,log_div (Graph.Z_pos _).ne' G.Z_pos.ne']
  apply (log_le_log_iff (hv _) (mul_pos (mul_pos (hv _) (hv _)) (exp_pos _))).mp
  rw [log_mul (mul_pos (hv _) (hv _)).ne' (exp_pos _).ne',
    log_mul (hv _).ne' (hv _).ne',log_exp,hl,hl,hl]
  exact by linarith only [hm,hm']

end FieldParity.Local.Slabs
#print axioms FieldParity.Local.Slabs.delete_two
