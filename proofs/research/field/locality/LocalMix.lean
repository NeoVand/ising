import LocalReach
noncomputable section
namespace FieldParity.Local
open IsingCover IsingCover.Graph Finset Real
open scoped Classical
variable {V E : Type*} (G : Graph V E) (a : Config V E)
variable [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

def avg (A : Finset V) := spinSum G A / G.Z
def cov (A B : Finset V) := spinJoint G A B / G.Z - avg G A * avg G B

theorem gks₁ (hK : ∀ i, 0 ≤ G.K i) (hh : ∀ v, 0 ≤ G.h v) (A : Finset V) :
    0 ≤ avg G A := by
  have h := pinned_sum G A ∅
  have he : spinSum G ∅ = G.Z := by simp [spinSum,monomial,Z]
  rw [he] at h
  have hp : 0 ≤ spinSum G A * G.Z := h ▸ sum_nonneg (fun b _ => mass_nonneg G hK hh b)
  exact div_nonneg (nonneg_of_mul_nonneg_left hp G.Z_pos) G.Z_pos.le

theorem gks₂ (hK : ∀ i, 0 ≤ G.K i) (hh : ∀ v, 0 ≤ G.h v) (A B : Finset V) :
    0 ≤ cov G A B := by
  unfold cov avg
  rw [FieldParity.covariance]
  apply div_nonneg _ (sq_nonneg _)
  apply sum_nonneg
  intro b _
  split
  · exact mass_nonneg G hK hh b
  · exact le_rfl

def large (A B : Finset V) (x : V) (s : ℕ) (b : Config V E) :=
  Parity G b (signs A B) ∧ Free G b (rep G b x) ∧ s ≤ (block G b x).card

theorem joint_le (A B : Finset V) :
    ∑ b ∈ univ.filter (fun b => Parity G b (signs A B)), mass G b ≤ G.Z^2 := by
  have h := joint G A B
  have he : Char (signs A B) := (source_char A).mul (source_char B)
  rw [sieve G _ he Char.trivial] at h
  have hf (b : Config V E) : Pass G b (untwisted E) (fun _ => 1) := by simp [Pass,base_flux]
  simp only [hf,and_true] at h
  rw [sum_filter,←h,sq]
  apply mul_le_mul_of_nonneg_right _ G.Z_pos.le
  unfold spinJoint Z
  apply sum_le_sum
  intro s _
  have hu (S : Finset V) : |monomial S s| = 1 := by
    rw [monomial,abs_prod]
    exact prod_eq_one (fun v _ => by cases s v <;> norm_num [spin])
  apply (le_abs_self _).trans
  rw [abs_mul,abs_mul,hu,hu,abs_of_pos (G.weight_pos s),mul_one,mul_one]

theorem large_le (hK : ∀ i, 0 ≤ G.K i) {h : ℝ} (hp : 0 ≤ h) (hh : ∀ v, h ≤ G.h v)
    (A B : Finset V) (x : V) (s : ℕ) :
    (∑ b ∈ univ.filter (large G A B x s), mass G b) ≤
      2 * G.Z^2 / (1 + cosh (2*h)^s) := by
  have ht := cosh_pos (2*h)
  rw [le_div_iff₀ (by positivity),mul_comm]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (joint_le G A B) (by norm_num))
  refine charging G hK (fun i => hp.trans (hh i)) x (large G A B x s)
    (fun b => Parity G b (signs A B)) _ (fun _ hb => hb.2.1)
    (fun b hb => product_floor G b hp hh x hb.2.2) ?_
  intro b hb T hT u
  rw [boundary_fill G b x hb.2.1 T hT]
  exact hb.1 u

def Apart (A B : Finset V) (d : ℕ) :=
  ∀ x ∈ B, ∀ y ∈ A, ∃ p : V → ℤ, Height G p ∧ p x + d ≤ p y

theorem mixing (hK : ∀ i, 0 ≤ G.K i) {h : ℝ} (hp : 0 ≤ h) (hh : ∀ v, h ≤ G.h v)
    {A B : Finset V} {d : ℕ} (hd : Apart G A B d) :
    cov G A B ≤ 2 * B.card / (1 + cosh (2*h)^(d+1)) := by
  have hz := G.Z_pos
  have hm := mass_nonneg G hK (fun i => hp.trans (hh i))
  unfold cov avg
  rw [FieldParity.covariance,div_le_iff₀ (by positivity)]
  calc
    _ ≤ ∑ x ∈ B, ∑ b ∈ univ.filter (large G A B x (d+1)), mass G b := by
      simp only [sum_filter]
      rw [sum_comm (s:=B)]
      apply sum_le_sum
      intro b _
      have ht (x : V) (_ : x ∈ B) :
          0 ≤ if large G A B x (d+1) b then mass G b else 0 := by split <;> simp [hm b]
      split_ifs with ha
      · by_cases he : mass G b = 0
        · exact he.le.trans (sum_nonneg ht)
        obtain ⟨x,hx,hf,y,hy,hw⟩ := witness_block G b ha.1 ha.2
        obtain ⟨p,hp',hs⟩ := hd x hx y hy
        have hc : large G A B x (d+1) b := ⟨ha.1,hf,distance G b he hp' hw hs⟩
        simpa only [ite_eq_left hc] using single_le_sum ht hx
      · exact sum_nonneg ht
    _ ≤ ∑ _ ∈ B, 2 * G.Z^2 / (1 + cosh (2*h)^(d+1)) :=
      sum_le_sum fun x _ => large_le G hK hp hh A B x _
    _ = _ := by rw [sum_const,nsmul_eq_mul]; ring

omit [DecidableEq E] in
theorem spin_cov (x y : V) : cov G {y} {x} = G.covariance y x := by
  simp [cov,avg,spinJoint,spinSum,monomial,Graph.covariance,Graph.mean,Graph.moment,mul_assoc]

theorem spin_bound (hK : ∀ i, 0 ≤ G.K i) {h : ℝ} (hp : 0 ≤ h) (hh : ∀ v, h ≤ G.h v)
    {x y : V} {p : V → ℤ} (hs : Height G p) {d : ℕ} (hd : p x + d ≤ p y) :
    0 ≤ G.covariance y x ∧ G.covariance y x ≤ 2 / (1 + cosh (2*h)^(d+1)) := by
  rw [← spin_cov]
  have hu : Apart G {y} {x} d := by
    simp only [Apart,mem_singleton,forall_eq]
    exact ⟨_,hs,hd⟩
  exact ⟨gks₂ G hK (fun i => hp.trans (hh i)) _ _,by simpa using mixing G hK hp hh hu⟩

end FieldParity.Local
#print axioms FieldParity.Local.gks₁
#print axioms FieldParity.Local.gks₂
#print axioms FieldParity.Local.joint_le
#print axioms FieldParity.Local.large_le
#print axioms FieldParity.Local.mixing
#print axioms FieldParity.Local.spin_bound
