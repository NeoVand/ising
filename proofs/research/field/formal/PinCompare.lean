import PinGas

open IsingCover Finset
noncomputable section
namespace HardPin
variable {V L : Type*} {P Q : E (Spin V)} {J : E (Pair V)}

def occ (i : V) (s : Spin V) : ℝ := if s i then 0 else 1

def cov (P : E (Spin V)) (i j : V) :=
  P (occ i * occ j) - P (occ i) * P (occ j)

theorem Prob.occBound (h : Prob P) (i : V) : |P (occ i)| ≤ 1 := by
  rw [← h.norm]
  apply abs_le.mpr
  rw [← map_neg]
  constructor <;> apply h.mono <;> intro s <;> simp [occ] <;> split <;> norm_num

theorem occ_gap (i : V) (t : Pair V) :
    |occ i t.1 - occ i t.2| ≤ gap i t := by
  cases h : t.1 i <;> cases g : t.2 i <;> norm_num [occ,gap,h,g]

theorem mul_delta {a b c d : ℝ} (hd : |d| ≤ 1) (ha : |a| ≤ 1) :
    |a*b - c*d| ≤ |a-c| + |b-d| := by
  rw [show a*b-c*d=(a-c)*d+a*(b-d) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul]
  exact add_le_add (mul_le_of_le_one_right (abs_nonneg _) hd)
    (mul_le_of_le_one_left (abs_nonneg _) ha)

theorem Joint.bound (h : Joint P Q J) (f : Spin V → ℝ) (g : Pair V → ℝ)
    (hg : ∀ t : Pair V, |f t.1-f t.2| ≤ g t) :
    |P f - Q f| ≤ J g := by
  rw [← h.left, ← h.right,← map_sub]
  exact (abs_lower h.toProb _).trans (h.mono hg)

theorem Joint.delta (h : Joint P Q J) (a : Prob P) (b : Prob Q) (i j : V) :
    |cov P i j - cov Q i j| ≤ 2 * (J (gap i) + J (gap j)) := by
  have hb := mul_delta (b.occBound j) (a.occBound i)
    (b := P (occ j)) (c := Q (occ i))
  have prod : |P (occ i * occ j) - Q (occ i * occ j)| ≤ J (gap i) + J (gap j) := by
    rw [← map_add]
    apply h.bound
    intro t
    exact (mul_delta (by simp [occ]; split <;> norm_num : |occ j t.2| ≤ 1)
      (by simp [occ]; split <;> norm_num : |occ i t.1| ≤ 1)).trans
      (add_le_add (occ_gap i t) (occ_gap j t))
  unfold cov
  rw [sub_sub_sub_comm]
  refine (abs_sub _ _).trans ?_
  linarith [h.bound _ _ (occ_gap i),h.bound _ _ (occ_gap j)]

theorem view_cov (r : V → Spin.Site) (u z : ℝ) (s : Finset Spin.Site) (i j : V) :
    cov (view r u z s) i j = Spin.cov s (Spin.gas Spin.cubic u z)
      (Spin.single (r i)) (Spin.single (r j)) := by
  have he (v : V) (A : Finset Spin.Site) :
      occ v (readGas r A) = Spin.single (r v) A := by
    by_cases h : r v ∈ A <;> simp [occ,readGas,Spin.single,Spin.hit,h]
  simp [cov,view,Spin.cov,he,Spin.mean,Spin.raw]

variable [Fintype V] [Fintype L] [DecidableEq V]
theorem full (G : Graph V L) : Prob (law G 1) := by
  apply law_prob (fun _ => zero_le_one)
  simpa [Graph.moment,Graph.Z] using G.Z_pos

theorem law_one (G : Graph V L) (f : Spin V → ℝ) :
    law G 1 f = G.moment f / G.Z := by
  simp [law,Graph.moment,Graph.Z]

theorem graph_cov (G : Graph V L) (i j : V) :
    G.covariance i j / 2 = 2 * cov (law G 1) i j := by
  let F : V → Spin V → ℝ := fun v s => spin (s v)
  have e (v : V) : F v = 1 - (2:ℝ) • occ v := by
    ext s; cases h : s v <;> norm_num [F,occ,spin,h]
  have ep : F i * F j =
      1 - (2:ℝ) • occ i - (2:ℝ) • occ j + (4:ℝ) • (occ i * occ j) := by
    rw [e,e]
    ext; simp; ring
  let P := law G 1
  change (G.moment (F i * F j) / G.Z - (G.moment (F i) / G.Z) *
    (G.moment (F j) / G.Z)) / 2 = 2 * cov P i j
  rw [← law_one,← law_one,← law_one,ep,e,e]
  simp only [P,cov,map_add,map_sub,map_smul,smul_eq_mul,(full G).norm]
  ring
end HardPin
#print axioms HardPin.Joint.delta
#print axioms HardPin.view_cov
#print axioms HardPin.graph_cov
