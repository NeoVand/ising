import ZeroGeometric
noncomputable section
namespace FieldParity.Local.Zero
open Finset IsingCover Real Filter Topology IsingWind.Flat
open scoped Classical
variable {V E : Type} [DecidableEq V]

variable [Fintype V] [Fintype E] (G : Graph V E) {B N : V → Finset V} {D : ℕ} {q : ℝ}

/-- The prefactor and exponential rate are uniform in both source sets. -/
theorem tail (hk : ∀ i, 0 ≤ G.K i) (hh : ∀ v, 0 ≤ G.h v)
    (hc : Cover G B N D) (hd : 0 < D) (hq : 0 ≤ q)
    (ht : ∀ (n : ℕ) {S : Finset V}, Sparse B S → S.card = 2*n → avg G S ≤ q^n)
    (hl : (D:ℝ)^4*q ≤ exp (-1)) (U W : Finset V) (x : V) (s : ℕ) :
    (∑ a ∈ univ.filter (large G U W x s), mass G a) / G.Z^2 ≤
      exp (1 - (s:ℝ)/(2*D)) := by
  let n := s / (2*D)
  have hn : 2*n*D ≤ s := by
    rw [mul_right_comm]
    exact Nat.mul_div_le _ _
  have hu : s < (n+1)*(2*D) := by
    have h := Nat.mod_lt s (by positivity : 0 < 2*D)
    have he : s%(2*D)+2*D*n = s := Nat.mod_add_div _ _
    rw [add_mul,one_mul,mul_comm n]
    omega
  apply (pack G hk hh hc hd hq ht U W x hn).trans
  apply (pow_le_pow_left₀ (by positivity) hl n).trans
  rw [← exp_nat_mul,exp_le_exp]
  have ht : (s:ℝ)/(2*D) < n+1 := (div_lt_iff₀ (by positivity)).mpr (by exact_mod_cast hu)
  linarith

theorem volume (hk : ∀ i, 0 ≤ G.K i) (hh : ∀ v, G.h v = 0)
    (hc : Cover G B N D) (hd : 0 < D) (hq : 0 ≤ q) (ht : small G B q)
    (hl : (D:ℝ)^4*q ≤ exp (-1)) (U W : Finset V) (x : V) (s : ℕ) :
    (∑ a ∈ univ.filter (large G U W x s), mass G a) / G.Z^2 ≤
      exp (1 - (s:ℝ)/(2*D)) :=
  tail G hk (fun v => (hh v).ge) hc hd hq (spin_sparse G hk hh hq ht) hl U W x s

theorem source_volume (hk : ∀ i, 0 ≤ G.K i) (hh : ∀ v, G.h v = 0)
    (hc : Cover G B N D) (hd : 0 < D) (hq : 0 ≤ q) (ht : small G B q)
    (hl : (D:ℝ)^4*q ≤ exp (-1)) (U W : Finset V) (x : V) (s : ℕ) :
    (∑ a ∈ univ.filter (rare G U W x s), mass G a) / G.Z^2 ≤
      exp (1 - (s:ℝ)/(2*D)) :=
  (from_large G hk (fun v => (hh v).ge) U W x s).trans (volume G hk hh hc hd hq ht hl U W x s)

end FieldParity.Local.Zero
#print axioms FieldParity.Local.Zero.tail
#print axioms FieldParity.Local.Zero.volume
#print axioms FieldParity.Local.Zero.source_volume
