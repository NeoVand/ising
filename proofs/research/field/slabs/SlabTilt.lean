import SlabEntropy

/-! Slab estimates for the physical cubic lattice. -/
noncomputable section
namespace FieldParity.Local.Slabs
open IsingCover Finset Real Filter Topology IsingWind.Flat TilePressure
open scoped Classical
variable {κ h : ℝ}

variable {I J D B : Type} [Fintype I] [LinearOrder I] [Fintype D] [Fintype B]

omit [LinearOrder I] in
theorem readback {F : Finset Pattern} {x : Pattern → I → Content} {T : Finset Bond}
    (cuts : ∀ P ∈ F, Cut P (x P) T)
    (fixed : ∀ P ∈ F, ∀ Q ∈ F, ∀ e ∈ T, P.state e = Q.state e) :
    Set.InjOn x F := by
  intro P hP Q hQ hx
  have p := cuts _ hP
  have q := cuts _ hQ
  have hs : P.sites = Q.sites := by rw [p.cover,q.cover,hx]
  have ht : P.state = Q.state := by
    funext e
    by_cases h : e ∈ T
    · exact fixed P hP Q hQ e h
    by_cases b : e ∈ P.sites ×ˢ P.sites
    · let f : State → ℝ := fun a => match a with
      | none => 1
      | some true => 2
      | some false => 0
      have hin : Function.Injective f := by
        intro u v
        rcases u with _|(_|_) <;> rcases v with _|(_|_) <;> norm_num [f]
      have bq : e ∈ Q.sites ×ˢ Q.sites := hs ▸ b
      apply hin
      rw [p.labels e b f rfl,q.labels e bq f rfl,ite_eq_right h,ite_eq_right h,hx]
    have bp : P.state e = none := by
      by_contra hp
      exact b (mem_product.mpr (P.confined e hp))
    have bq : Q.state e = none := by
      by_contra hq
      rw [hs] at b
      exact b (mem_product.mpr (Q.confined e hq))
    exact bp.trans bq.symm
  cases P
  cases Q
  simp_all only

/-- A record specifies the cuts, row sources and fixed extra pieces.
A cut state is fixed throughout one fiber. -/
structure Record (I : Type) [Fintype I] [LinearOrder I] (F : Finset Pattern)
    (h L K : ℝ) (w l k r : ℕ) where
  rows : I → Row
  T : Finset Bond
  x : Pattern → I → Content
  S : Finset I
  cuts : T.card ≤ w
  count : S.card = r
  fixed : ∀ P ∈ F, ∀ Q ∈ F, ∀ e ∈ T, P.state e = Q.state e
  bonds : ∀ P ∈ F, Cut P (x P) T
  profiles : ∀ P ∈ F, separated (fun i => support (x P i)) univ h L
  pieces : ∀ P ∈ F, ∀ i, (rows i).accepts (x P i)
  ports : ∀ i, (rows i).upper.card * ((rows i).lower.card:ℝ) ≤ K
  large : ∀ i ∈ S, flagged l (rows i)
  lengths : (∑ i, (rows i).gap) + 2*S.card = k

variable {K L δ n : ℝ} {w l k r : ℕ}

def factor (κ h m K L : ℝ) (w l r N : ℕ) :=
  overhead κ h L N w * (K^N * (2 * exp (2*m - log (cosh (2*h)) * l))^r)

theorem records (hk : 0 < κ) (hh : 0 ≤ h) (hl : 0 ≤ L) (hK : 0 ≤ K)
    (F : Finset Pattern) (id : Pattern → J)
    (data : ∀ j ∈ F.image id, Nonempty (Record I (F.filter (fun p => id p = j)) h L K w l k r))
    (label : J → B) (code : J → D → ℤ)
    (hi : Set.InjOn (fun j => (label j,code j)) (F.image id)) (hd : 0 < δ)
    (hs : ∀ j ∈ F.image id, (∑ i, |(code j i:ℝ)|) ≤ n) :
    exp (axial hk hh * k) * (∑ P ∈ F, P.weight κ h) ≤
      exp (δ*n) * (Fintype.card B * ConeMass.Ksum δ ^ Fintype.card D) *
        factor κ h (axial hk hh) K L w l r (Fintype.card I) := by
  let C := factor κ h (axial hk hh) K L w l r (Fintype.card I)
  have hp : 0 ≤ C := by unfold C factor overhead; positivity
  rw [mul_sum]
  apply le_trans (fiber_sum F id (fun p => exp (axial hk hh * k) * p.weight κ h) (fun _ => C) ?_)
  · rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (record_count _ label code hi hd hs) hp
  intro j hj
  obtain ⟨a⟩ := data j hj
  have ht := fixed_record hk hh hl a.rows _ a.T a.x a.S l k K (readback a.bonds a.fixed) a.bonds a.profiles
    a.pieces a.ports a.large a.lengths
  rw [←mul_sum]
  rw [a.count] at ht
  apply ht.trans
  unfold C factor overhead
  gcongr
  · exact one_le_exp_iff.mpr (by positivity)
  exact a.cuts

/-- Constants per selected slab can be absorbed at a fixed scale l. -/
theorem absorb {a b d : ℝ} (ha : 0 < a)
    (hδ : δ*n ≤ a*k/512) (hg : (k:ℝ) ≤ 128*l*r)
    (hl : log b + log d ≤ a*l/2) (hb : 0 < b) (hd : 0 < d) :
    exp (δ*n) * b^r * (d * exp (-(a*l)))^r ≤ exp (-(a/512)*k) := by
  rw [mul_pow,←exp_log hb,←exp_log hd,←exp_nat_mul,←exp_nat_mul,←exp_nat_mul,
    ←exp_add,←exp_add,←exp_add,exp_le_exp]
  linarith only [hδ,mul_le_mul_of_nonneg_left hg ha.le,
    mul_le_mul_of_nonneg_right hl (Nat.cast_nonneg r : 0 ≤ (r:ℝ))]

end FieldParity.Local.Slabs
#print axioms FieldParity.Local.Slabs.readback
#print axioms FieldParity.Local.Slabs.records
#print axioms FieldParity.Local.Slabs.absorb
