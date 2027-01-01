import LocalResults

/-! A single hypothesis on marked free blocks, independent of any field gap. -/
noncomputable section
namespace FieldParity.Local.Zero
open IsingCover IsingCover.Graph Finset Real
open scoped Classical

def Control {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] (G : Graph V E) (c : ℝ) :=
  ∀ (U W : Finset V) (x : V) (s : ℕ),
    (∑ a ∈ univ.filter (large G U W x s), mass G a) / G.Z^2 ≤ exp (1 - c*s)

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable {G : Graph V E} {c : ℝ}

theorem Control.mixing (ht : Control G c) (hk : ∀ e, 0 ≤ G.K e) (hh : ∀ v, 0 ≤ G.h v)
    {A B : Finset V} {d : ℕ} (hd : Apart G A B d) :
    cov G A B ≤ B.card * exp (1 - c*(d+1)) := by
  have hm := mass_nonneg G hk hh
  unfold cov avg
  rw [FieldParity.covariance]
  calc
    _ ≤ (∑ x ∈ B, ∑ b ∈ univ.filter (large G A B x (d+1)), mass G b) / G.Z^2 := by
      apply div_le_div_of_nonneg_right _ (sq_nonneg _)
      simp only [sum_filter]
      rw [sum_comm (s:=B)]
      apply sum_le_sum
      intro b _
      have hn (x : V) (_ : x ∈ B) :
          0 ≤ if large G A B x (d+1) b then mass G b else 0 := by split <;> simp [hm b]
      split_ifs with ha
      · by_cases he : mass G b = 0
        · exact he.le.trans (sum_nonneg hn)
        obtain ⟨x,hx,hf,y,hy,hw⟩ := witness_block G b ha.1 ha.2
        obtain ⟨p,hp,hs⟩ := hd x hx y hy
        have hc : large G A B x (d+1) b := ⟨ha.1,hf,distance G b he hp hw hs⟩
        simpa only [ite_eq_left hc] using single_le_sum hn hx
      · exact sum_nonneg hn
    _ ≤ ∑ _ ∈ B, exp (1 - c*(d+1)) := by
      rw [sum_div]
      exact sum_le_sum fun x _ => by simpa using ht A B x (d+1)
    _ = _ := by rw [sum_const,nsmul_eq_mul]

theorem Control.spin (ht : Control G c) (hk : ∀ e, 0 ≤ G.K e) (hh : ∀ v, 0 ≤ G.h v)
    {x y : V} {p : V → ℤ} (hs : Height G p) {d : ℕ} (hd : p x + d ≤ p y) :
    0 ≤ G.covariance y x ∧ G.covariance y x ≤ exp (1 - c*(d+1)) := by
  rw [←spin_cov]
  have hu : Apart G {y} {x} d := by
    simp only [Apart,mem_singleton,forall_eq]
    exact ⟨_,hs,hd⟩
  exact ⟨gks₂ G hk hh _ _,by simpa using ht.mixing hk hh hu⟩

end FieldParity.Local.Zero
#print axioms FieldParity.Local.Zero.Control.mixing
#print axioms FieldParity.Local.Zero.Control.spin

