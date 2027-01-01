import ZeroExtract
noncomputable section
namespace FieldParity.Local.Zero
open Finset IsingCover Real Filter Topology IsingWind.Flat
open scoped Classical
variable {V E : Type} [DecidableEq V]

variable [Fintype V] [Fintype E] (G : Graph V E) {B N : V → Finset V} {D : ℕ} {q : ℝ}

/-- Finite criterion with no source cost. We can forget the second
source constraint when selecting the large connected component. -/
theorem pack (hk : ∀ i, 0 ≤ G.K i) (hh : ∀ v, 0 ≤ G.h v)
    (hc : Cover G B N D) (hd : 0 < D) (hq : 0 ≤ q)
    (ht : ∀ (n : ℕ) {S : Finset V}, Sparse B S → S.card = 2*n → avg G S ≤ q^n)
    (U W : Finset V) (x : V) {s n : ℕ} (hs : 2*n*D ≤ s) :
    (∑ a ∈ univ.filter (large G U W x s), mass G a) / G.Z^2 ≤ ((D:ℝ)^4*q)^n := by
  have h₀ : ∀ v, 0 ≤ G.h v := hh
  by_cases hz : n = 0
  · rw [hz,pow_zero,div_le_one (by have := G.Z_pos; positivity)]
    apply le_trans _ (joint_le G U W)
    exact sum_le_sum_of_subset_of_nonneg (fun a ha =>
      mem_filter.mpr ⟨mem_univ _,(mem_filter.mp ha).2.1⟩) (fun a _ _ => mass_nonneg G hk h₀ a)
  let k := 2*n-1
  let T := (tours N x (2*k)).filter (fun S => Sparse B S ∧ S.card = 2*n)
  have hcount : (T.card:ℝ) ≤ (D:ℝ)^(4*n) := by
    exact_mod_cast (card_filter_le _ _).trans ((tours_count hc.fan x (2*k)).trans
      (Nat.pow_le_pow_right hd (show 2*k ≤ 4*n by unfold k; omega)))
  have hhit (a : Config V E) (hm : mass G a ≠ 0) (ha : large G U W x s a) :
      ∃ S ∈ T, visit G U W x S a := by
    have hp := Nat.mul_lt_mul_of_pos_right (show k < 2*n by unfold k; omega) hd
    obtain ⟨S,hS,hn,hsp,hb⟩ := extract G hc hm x k (hp.trans_le (hs.trans ha.2.2))
    exact ⟨S,mem_filter.mpr ⟨hb.mem,hsp,by unfold k at hn; omega⟩,ha.1,hS⟩
  apply (union_charge G hk h₀ T _ (visit G U W x) hhit).trans
  calc
    _ ≤ ∑ _ ∈ T, q^n := by
      apply sum_le_sum
      intro S hS
      obtain ⟨hsp,hn⟩ := (mem_filter.mp hS).2
      exact (visit_bound G hk h₀ U W x (T:=S) (by rw [hn]; exact even_two_mul _)).trans
        (ht n hsp hn)
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul,mul_pow,←pow_mul]
      exact mul_le_mul_of_nonneg_right hcount (pow_nonneg hq _)

theorem geometric (hk : ∀ i, 0 ≤ G.K i) (hh : ∀ v, G.h v = 0)
    (hc : Cover G B N D) (hd : 0 < D) (hq : 0 ≤ q) (ht : small G B q)
    (U W : Finset V) (x : V) {s n : ℕ} (hs : 2*n*D ≤ s) :
    (∑ a ∈ univ.filter (large G U W x s), mass G a) / G.Z^2 ≤ ((D:ℝ)^4*q)^n :=
  pack G hk (fun v => (hh v).ge) hc hd hq (spin_sparse G hk hh hq ht) U W x hs

theorem from_large (hk : ∀ e, 0 ≤ G.K e) (hh : ∀ v, 0 ≤ G.h v)
    (U W : Finset V) (x : V) (s : ℕ) :
    (∑ a ∈ univ.filter (rare G U W x s), mass G a) / G.Z^2 ≤
      (∑ a ∈ univ.filter (large G U W x s), mass G a) / G.Z^2 := by
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  apply sum_le_sum_of_subset_of_nonneg _ (fun a _ _ => mass_nonneg G hk hh a)
  intro a ha
  obtain ⟨hp,hf,hs⟩ := (mem_filter.mp ha).2
  exact mem_filter.mpr ⟨mem_univ _,hp.1,hf,hs⟩

end FieldParity.Local.Zero
#print axioms FieldParity.Local.Zero.pack
#print axioms FieldParity.Local.Zero.geometric
#print axioms FieldParity.Local.Zero.from_large
