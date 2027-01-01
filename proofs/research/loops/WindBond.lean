import WindSpin

/-!
# Transporting the shell estimate to arbitrary local bond events

Exchange a deterministic set of bond coordinates between two samples.
This proves both locality of the conditional response and its exact
factorization on disjoint regions. Average over each Ising replica.
-/
open IsingCover IsingBuffer IsingCost Finset
open IsingBuffer.Ising (response response_nonneg response_all)
open scoped Classical
noncomputable section
namespace IsingWind

variable {V E : Type*} {G : Graph V E} {U W : V → Prop} {A B : Mask E → Prop}
  [Fintype E] [DecidableEq E]

omit [DecidableEq E] in
theorem kernel_exchange (L : E → Prop) {x y u v : Spin V}
    (he : ∀ e, ¬ L e → x (G.src e) = u (G.src e) ∧ x (G.dst e) = u (G.dst e) ∧
      y (G.src e) = v (G.src e) ∧ y (G.dst e) = v (G.dst e)) (ω σ : Mask E) :
    G.kernel (Graph.untwisted E) (x,y) ω * G.kernel (Graph.untwisted E) (u,v) σ =
    G.kernel (Graph.untwisted E) (x,y) (splice L ω σ) *
      G.kernel (Graph.untwisted E) (u,v) (splice L σ ω) := by
  simp only [Graph.kernel,← prod_mul_distrib]
  apply Fintype.prod_congr
  intro e
  by_cases h : L e
  · simp [splice,h]
  obtain ⟨h₁,h₂,h₃,h₄⟩ := he e h
  simp [splice,h,h₁,h₂,h₃,h₄,mul_comm]

theorem exchange (L : E → Prop) {x y u v : Spin V}
    (he : ∀ e, ¬ L e → x (G.src e) = u (G.src e) ∧ x (G.dst e) = u (G.dst e) ∧
      y (G.src e) = v (G.src e) ∧ y (G.dst e) = v (G.dst e))
    {C D : Mask E → Prop} (h : ∀ ω σ, A ω ∧ B σ ↔ C (splice L ω σ) ∧ D (splice L σ ω)) :
    response G A x y * response G B u v = response G C x y * response G D u v := by
  unfold response
  rw [Fintype.sum_mul_sum,Fintype.sum_mul_sum,← Fintype.sum_prod_type',← Fintype.sum_prod_type']
  apply Fintype.sum_equiv (swap L)
  rintro ⟨ω,σ⟩
  simp only [pair_ite]
  simp only [swap,Equiv.coe_fn_mk,h ω σ,kernel_exchange L he ω σ]
  congr 1

theorem response_local (ha : Local G U A) {x y u v : Spin V}
    (hx : ∀ i, U i → x i = u i) (hy : ∀ i, U i → y i = v i) :
    response G A x y = response G A u v := by
  let L := fun e => ¬ (U (G.src e) ∧ U (G.dst e))
  have he : ∀ e, ¬ L e → x (G.src e) = u (G.src e) ∧ x (G.dst e) = u (G.dst e) ∧
      y (G.src e) = v (G.src e) ∧ y (G.dst e) = v (G.dst e) := by
    intro e h
    obtain ⟨h₁,h₂⟩ := not_not.mp h
    exact ⟨hx _ h₁,hx _ h₂,hy _ h₁,hy _ h₂⟩
  have hh : response G A x y * response G (fun _ => True) u v =
      response G (fun _ => True) x y * response G A u v := by
    apply exchange L he
    intro ω σ
    simp only [and_true,true_and]
    exact ha _ _ fun e hs ht => by simp [splice,L,hs,ht]
  simpa only [response_all,mul_one,one_mul] using hh

theorem response_joint (ha : Local G U A) (hb : Local G W B) (hd : ∀ i, U i → ¬ W i)
    (x y : Spin V) : response G (fun ω => A ω ∧ B ω) x y =
      response G A x y * response G B x y := by
  let L := fun e => U (G.src e) ∧ U (G.dst e)
  have he : response G A x y * response G B x y =
      response G (fun ω => A ω ∧ B ω) x y * response G (fun _ => True) x y := by
    apply exchange L (fun _ _ => ⟨rfl,rfl,rfl,rfl⟩)
    intro ω σ
    rw [and_true]
    exact and_congr (ha _ _ (fun e hs ht => by simp [splice,L,hs,ht]))
      (hb _ _ (fun e hs _ => by
        have hn : ¬ U (G.src e) := fun k => hd _ k hs
        simp [splice,L,hn]))
  simpa only [response_all,mul_one] using he.symm

variable [Fintype V] [DecidableEq V]

theorem prob_avg (G : Graph V E) (A : Mask E → Prop) :
    G.prob A = avg G (fun x => avg G (response G A x)) := by
  have he (ω : Mask E) :
      (if A ω then G.mass ω else 0) =
      ∑ x : Spin V, ∑ y : Spin V, G.weight x * (G.weight y *
        if A ω then G.kernel (Graph.untwisted E) (x,y) ω else 0) := by
    by_cases h : A ω <;> simp [h,Graph.mass_formula,mul_assoc]
  unfold Graph.prob
  simp_rw [he]
  rw [sum_comm]
  simp only [avg,Graph.moment,response,div_eq_mul_inv,Finset.mul_sum,Finset.sum_mul,
    sq]
  apply Fintype.sum_congr
  intro x
  rw [sum_comm]
  apply Fintype.sum_congr
  intro y
  apply Fintype.sum_congr
  intro ω
  ring

omit [DecidableEq E] in
theorem avg_mono (G : Graph V E) {f g : Spin V → ℝ} (h : ∀ x, f x ≤ g x) :
    avg G f ≤ avg G g :=
  div_le_div_of_nonneg_right (sum_le_sum (fun x _ =>
    mul_le_mul_of_nonneg_left (h x) (G.weight_pos _).le)) G.Z_pos.le

omit [DecidableEq E] in
theorem avg_mul (G : Graph V E) (c : ℝ) (f : Spin V → ℝ) :
    avg G (fun x => c * f x) = c * avg G f := by
  unfold avg Graph.moment
  rw [← mul_div_assoc,Finset.mul_sum]
  congr 1
  exact Fintype.sum_congr _ _ (fun _ => by ring)

theorem response_depends (ha : Local G U A) :
    Depends U (fun x => avg G (response G A x)) := by
  intro x y he
  have hf : response G A x = response G A y := by
    funext a
    exact response_local ha he (fun _ _ => rfl)
  exact congrArg (avg G) hf

theorem bond_upper (hk : ∀ e, 0 ≤ G.K e) (ha : Local G U A)
    (hb : Local G W B) (hd : ∀ i, U i → ¬ W i) (hs : SpinBound G U W) :
    G.prob (fun ω => A ω ∧ B ω) ≤ 2 * G.prob A * G.prob B := by
  let f := fun x => avg G (response G A x)
  let g := fun x => avg G (response G B x)
  have hf (x : Spin V) : 0 ≤ f x := avg_nonneg (response_nonneg hk _ x) G
  have hg (x : Spin V) : 0 ≤ g x := avg_nonneg (response_nonneg hk _ x) G
  have h₁ (x : Spin V) :
      avg G (response G (fun ω => A ω ∧ B ω) x) ≤ 4/3 * (f*g) x := by
    have he : response G (fun ω => A ω ∧ B ω) x = response G A x * response G B x :=
      funext (response_joint ha hb hd x)
    rw [he,Pi.mul_apply,← mul_assoc]
    exact hs _ _ (fun _ _ h => response_local ha (fun _ _ => rfl) h)
      (fun _ _ h => response_local hb (fun _ _ => rfl) h)
      (response_nonneg hk _ _) (response_nonneg hk _ _)
  have h₂ := hs f g (response_depends ha) (response_depends hb) hf hg
  rw [prob_avg,prob_avg G A,prob_avg G B]
  refine (avg_mono G h₁).trans ?_
  rw [avg_mul]
  change 4/3 * avg G (f*g) ≤ 2 * avg G f * avg G g
  linarith [mul_nonneg (avg_nonneg hf G) (avg_nonneg hg G)]

end IsingWind

#print axioms IsingWind.kernel_exchange
#print axioms IsingWind.exchange
#print axioms IsingWind.response_local
#print axioms IsingWind.response_joint
#print axioms IsingWind.prob_avg
#print axioms IsingWind.response_depends
#print axioms IsingWind.bond_upper
