import PinSpin
open Finset IsingCover IsingWind IsingBuffer
open scoped Classical
noncomputable section
namespace HardPin
variable {V L D : Type*} [Fintype V] [Fintype L] [DecidableEq V]
  {G : Graph V L} {f g : Spin V → ℝ} {J : E (Pair V)}

omit [Fintype V] [DecidableEq V] in
theorem abs_lower (h : Prob J) (f : Pair V → ℝ) :
    |J f| ≤ J (fun t => |f t|) := by
  apply abs_le.mpr
  refine ⟨?_,h.mono (fun t => le_abs_self (f t))⟩
  rw [← map_neg]
  exact h.mono fun t => neg_abs_le _

def patch (S : V → Prop) (i : V) (t : Pair V) : ℝ :=
  if S i then gap i t else 0

theorem point_mark (S : V → Prop) (t : Pair V) :
    ∑ s, |mark S s t.1 - mark S s t.2| ≤ 2 * ∑ i, patch S i t := by
  have hn (i : V) : 0 ≤ patch S i t := by unfold patch gap; split_ifs <;> norm_num
  by_cases h : ∀ i, S i → t.1 i = t.2 i
  · have he : readOn S t.1 = readOn S t.2 := by
      ext i; by_cases hi : S i <;> simp [readOn,splice,hi,h i]
    simp only [mark,he,sub_self,abs_zero,sum_const_zero]
    exact mul_nonneg (by norm_num) (sum_nonneg fun i _ => hn i)
  push Not at h
  obtain ⟨i,hi,hne⟩ := h
  have hs := single_le_sum (f:=fun j => patch S j t) (fun j _ => hn j) (mem_univ i)
  rw [show patch S i t = 1 by simp [patch,hi,gap,hne]] at hs
  refine (sum_le_sum (fun s _ => abs_sub (mark S s t.1) (mark S s t.2))).trans ?_
  have mass (x : Spin V) : ∑ s, |mark S s x| = 1 := by simp [mark,apply_ite abs]
  rw [sum_add_distrib,mass,mass]
  linarith

theorem tv_bound (h : Joint (law G f) (law G g) J)
    (S : V → Prop) {r : ℝ} (hr : 0 ≤ r) (hg : ∀ i, S i → J (gap i) ≤ r) :
    TV (shell G S f) (shell G S g) ≤ Fintype.card V * r := by
  let A := fun (s : Spin V) (t : Pair V) => |mark S s t.1 - mark S s t.2|
  have l : ∑ s, J (A s) ≤ 2 * ∑ i, J (patch S i) := by
    rw [← map_sum,← map_sum,← smul_eq_mul,← map_smul]
    exact h.mono fun t => by simp [Finset.sum_apply,A,point_mark]
  have b : ∑ i, J (patch S i) ≤ Fintype.card V * r := by
    calc
      _ ≤ ∑ _ : V, r := by
        apply sum_le_sum; intro i _
        by_cases hi : S i
        · simpa [show patch S i = gap i by ext; simp [patch,hi]] using hg i hi
        · rw [show patch S i = 0 by ext; simp [patch,hi], map_zero]; exact hr
      _ = _ := by simp
  apply (div_le_iff₀ (by norm_num : (0:ℝ)<2)).mpr
  refine (sum_le_sum (g:=fun s => J (A s)) ?_).trans (by linarith)
  intro s _
  rw [← mark_mean,← mark_mean,← h.left,← h.right,← map_sub]
  exact abs_lower h.toProb _

variable [Fintype D] {T : Type*} [MetricSpace T] {z : V → T} {δ : ℝ}
structure Contract (G : Graph V L) (z : V → T) (δ : ℝ) (D : Type*) [Fintype D] where
  neigh : V → D → V
  size : Fintype.card D ≤ 6
  prob : V → Spin V → ℝ
  step : ∀ i d, dist (z i) (z (neigh i d)) ≤ δ
  odds : ∀ i, Odds G i (prob i)
  cap : ∀ i t, |prob i t.1 - prob i t.2| ≤
    (1/20:ℝ) * ∑ d, gap (neigh i d) t

theorem Contract.backward (C : Contract G z δ D) {P Q : E (Spin V)}
    (h : Joint P Q J) {I : ℕ → V → Prop} {ε : ℝ} (he : 0 ≤ ε)
    (step : ∀ k i, I (k+1) i → ∀ d, I k (C.neigh i d))
    (hc : ∀ k i, I (k+1) i → J (gap i) ≤ J (fun t => |C.prob i t.1 - C.prob i t.2|) + ε)
    (k : ℕ) (i : V) (hi : I k i) :
    J (gap i) ≤ (1/2:ℝ)^k + 2*ε := by
  induction k generalizing i with
  | zero => rw [pow_zero]; linarith [(h.gapRange i).2]
  | succ k ih =>
    have st (d : D) := ih _ (step k i hi d)
    have b : ∑ d, J (gap (C.neigh i d)) ≤ 6 * ((1/2:ℝ)^k + 2*ε) := by
      refine (sum_le_sum (fun d _ => st d)).trans ?_
      rw [sum_const,card_univ,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast C.size) (by positivity)
    have l : J (fun t => |C.prob i t.1 - C.prob i t.2|) ≤
        (1/20:ℝ) * ∑ d, J (gap (C.neigh i d)) := by
      rw [← map_sum,← smul_eq_mul,← map_smul]
      apply h.mono
      intro t
      simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul] using C.cap i t
    rw [pow_succ]
    linarith [hc k i hi,show 0 ≤ (1/2:ℝ)^k by positivity]

theorem Contract.propagate (C : Contract G z δ D) (hd : 0 ≤ δ)
    {P Q : E (Spin V)} (h : Joint P Q J) {U : V → Prop} {ε : ℝ} (he : 0 ≤ ε)
    (hc : ∀ i, ¬ U i → J (gap i) ≤ J (fun t => |C.prob i t.1 - C.prob i t.2|) + ε)
    (k : ℕ) (i : V) (hi : ∀ x, U x → k * δ < dist (z x) (z i)) :
    J (gap i) ≤ (1/2:ℝ)^k + 2*ε := by
  refine C.backward h (I:=fun k i => ∀ x, U x → k * δ < dist (z x) (z i)) he ?_ ?_ k i hi
  · intro n v hv d x hx
    have hx' := hv x hx
    rw [Nat.cast_add,Nat.cast_one] at hx'
    linarith [C.step v d,dist_triangle_right (z x) (z v) (z (C.neigh v d))]
  · intro n v hv
    apply hc
    intro u
    have hw := hv v u
    rw [dist_self] at hw
    exact (not_lt.mpr (mul_nonneg (by positivity) hd)) hw

theorem Contract.pins (C : Contract G z δ D) (hd : 0 ≤ δ) (k : ℕ)
    (small : (Fintype.card V : ℝ) * (2 * (1/2:ℝ)^k) ≤ 1/12) :
    PinMix G z (k*δ) := by
  intro U S far m hm
  have hn : ∀ s, 0 ≤ maskPin U m s := by intro s; unfold maskPin; split <;> norm_num
  have hp : 0 < G.moment 1 := by simpa [Graph.moment,Graph.Z] using G.Z_pos
  let ε := (1/2:ℝ)^k / 2
  obtain ⟨J,h,hs⟩ := near (law_prob (fun _ => zero_le_one) hp)
    (law_prob hn hm) (show 0 < ε by unfold ε; positivity)
  have hc (i : V) (hi : ¬U i) : J (gap i) ≤
      J (fun t => |C.prob i t.1 - C.prob i t.2|) + ε := by
    apply hs i _ (stationary (C.odds i) (fun _ => rfl)) (stationary (C.odds i) ?_)
    intro s
    have e : readOn U (turn i s) = readOn U s := by
      ext j
      by_cases hj : j = i
      · simp [readOn,splice,hj,hi]
      · simp [readOn,splice,turn,hj]
    simp [maskPin,e]
  refine (tv_bound h S (by positivity) ?_).trans small
  intro i hi
  have l := C.propagate hd h (show 0 ≤ ε by unfold ε; positivity) hc k i
    (fun x hx => far x hx i hi)
  unfold ε at l
  linarith

end HardPin
#print axioms HardPin.Contract.pins
#print axioms HardPin.tv_bound
#print axioms HardPin.Contract.propagate
