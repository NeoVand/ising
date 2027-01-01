import CostGlobal

/-!
# Two geometry-independent analytic inputs

Uniform upper comparison on arbitrary separated patches and a short
distance covariance upper bound imply every test estimate used in the
winding proof. Neither input refers to a support, a winding, or a period.
-/

open IsingCover Finset Filter IsingTower Metric
open scoped Classical
noncomputable section
namespace IsingCost

variable {T : Type*} [MetricSpace T]
section Finite
variable {V E I : Type*}

def Local (G : Graph V E) (U : V → Prop) (A : Mask E → Prop) :=
  ∀ ω σ, (∀ e, U (G.src e) → U (G.dst e) → ω e = σ e) → (A ω ↔ A σ)

theorem Local.all {G : Graph V E} {U : I → V → Prop} {A : I → Mask E → Prop}
    (F : Finset I) (h : ∀ i ∈ F, Local G (U i) (A i)) :
    Local G (fun x => ∃ i ∈ F, U i x) (fun ω => ∀ i ∈ F, A i ω) := by
  intro ω σ he
  exact forall_congr' (fun i => forall_congr' fun hi => h _ hi ω σ
    (fun e hx hy => he e ⟨i,hi,hx⟩ ⟨i,hi,hy⟩))

theorem Test.loc {G : Graph V E} {W : Test V E} {U : V → Prop}
    (hu : ∀ e, W.patch e = true → ∀ x, x = G.src e ∨ x = G.dst e →
      Bands.lo W.h W.u W.i-W.u ≤ W.f x → W.f x ≤ Bands.hi W.h W.u W.i+W.u → U x) :
    Local G U (W.event G) := by
  intro ω σ he
  let R := G.onDis (Bands.layer W.f W.u (Bands.lo W.h W.u W.i) (Bands.hi W.h W.u W.i))
  have hh : ω ⊓ W.patch ⊓ R = σ ⊓ W.patch ⊓ R := by
    ext e
    by_cases h₁ : W.patch e = true
    · by_cases h₂ : R e = true
      · simp only [R,Graph.onDis,Bands.layer,Bool.and_eq_true,decide_eq_true_eq] at h₂
        have hx := hu e h₁ _ (.inl rfl) h₂.1.1 h₂.1.2
        have hy := hu e h₁ _ (.inr rfl) h₂.2.1 h₂.2.2
        simp [he e hx hy]
      simp [Bool.eq_false_iff.mpr h₂]
    simp [Bool.eq_false_iff.mpr h₁]
  unfold Test.event Bands.bandEvent Bands.crossing
  rw [hh]

variable [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

def Ratio (G : Graph V E) (z : V → T) (δ : ℝ) :=
  ∀ U W : V → Prop, (∀ x, U x → ∀ y, W y → δ < dist (z x) (z y)) →
  ∀ A B, Local G U A → Local G W B →
    G.prob (fun ω => A ω ∧ B ω) ≤ 2 * G.prob A * G.prob B

theorem Ratio.separated {G : Graph V E} {z : V → T} {δ : ℝ} (h : Ratio G z δ)
    {A : I → Mask E → Prop} {F : Finset I} (U : I → V → Prop)
    (hl : ∀ i ∈ F, Local G (U i) (A i))
    (hs : ∀ i ∈ F, ∀ j ∈ F, i ≠ j → ∀ x, U i x → ∀ y, U j y → δ < dist (z x) (z y)) :
    Separated G A F := by
  intro i hi J hj hn
  let B := fun ω => ∀ j ∈ J, A j ω
  have he : (fun ω => ∀ j ∈ insert i J, A j ω) = fun ω => A i ω ∧ B ω := by
    ext ω
    simp [B]
  unfold meet
  rw [he]
  refine h (U i) (fun x => ∃ j ∈ J, U j x) ?_ _ _ (hl i hi)
    (Local.all J (fun j h' => hl j (hj h')))
  rintro x hx y ⟨j,hj',hy⟩
  exact hs i hi j (hj hj') (fun h => hn (h.symm ▸ hj')) x hx y hy

theorem Ratio.plans {G : Graph V E} {z : V → T} {δ : ℝ} (h : Ratio G z δ)
    [Fintype I] {W : I → Plan T} {S : Set T} {R : I → Set T} {a r : ℝ}
    (hw : Plan.Partition W S R a r δ) :
    Separated G (fun k => (Plan.test W (fun i => (W i).radial z)
      (fun i => G.onDis ((W i).core z δ)) k).event G) (Plan.labels W) := by
  apply h.separated (fun k x => Plan.BandPatch W δ k (z x))
  · intro i _
    apply Test.loc
    intro e he x he' hl hh
    simp only [Plan.test,Graph.onDis,Plan.core,Bool.and_eq_true,decide_eq_true_eq] at he
    exact ⟨by rcases he' with rfl|rfl; exact he.1; exact he.2,hl,hh⟩
  exact fun _ hi _ _ hne _ hx _ hy => hw.apart hi hne hx hy

theorem Ratio.pack {G : Graph V E} {z : V → T} {b : ℝ} (h : Ratio G z (b/2))
    {S : Set T} {F : Finset T} (hf : Packing S b F) (hb : 0 < b) :
    Separated G (fun p => (radialTest E z p hb).event G) F := by
  apply h.separated (fun p x => dist (z x) p ≤ 7*b/32)
  · intro p _
    apply Test.loc
    intro e _ x _ _ hh
    simp only [radialTest,Bands.hi,Nat.cast_zero,zero_add,one_mul] at hh
    linarith
  exact fun p hp q hq hn _ hx _ hy => radial_apart (hf.2 p hp q hq hn) hb hx hy

def Short (G : Graph V E) (z : V → T) (a B : ℝ) (n : ℕ) :=
  ∀ x y, x ≠ y → dist (z x) (z y) ≤ 2*a →
    G.covariance x y / 2 ≤ B * scale (dist (z x) (z y)) n

omit [DecidableEq E] in
theorem Short.test {G : Graph V E} {z : V → T} {a B : ℝ} {n : ℕ}
    (h : Short G z a B n) (hb : 0 ≤ B) {W : Test V E} {q : T}
    (hf : ∀ x, W.f x = dist q (z x)) (ht : Bands.hi W.h W.u W.i+W.u ≤ a)
    {x y : V} (hp : W.pair G x y) :
    G.covariance x y / 2 ≤ B * scale (W.f y - W.f x) n := by
  have hy' := hp.2.2.2.1
  have hdiff := Test.price_le hp
  have hpos : 0 < W.price := sub_pos.mpr W.width
  rw [hf x,hf y] at hdiff
  rw [hf y] at hy'
  rw [hf x,hf y]
  have hxy := dist_triangle_left (z x) (z y) q
  have hd := dist_triangle q (z x) (z y)
  have hv := h x y (Test.pair_ne hp) (by linarith)
  exact hv.trans (mul_le_mul_of_nonneg_left (scale_anti (by linarith) n) hb)

end Finite


variable {V E : ℕ → Type*} [∀ n, Fintype (V n)] [∀ n, Fintype (E n)]
  [∀ n, DecidableEq (V n)] [∀ n, DecidableEq (E n)]
  {G : ∀ n, Graph (V n) (E n)} {z : ∀ n, V n → T}

/-- The local analytic inputs for varying graphs and embeddings. -/
structure Analytic (G : ∀ n, Graph (V n) (E n)) (z : ∀ n, V n → T) (a : ℝ) : Prop where
  radius : 0 < a
  ferromagnetic : ∀ᶠ n in atTop, ∀ e, 0 ≤ (G n).K e
  mixing : ∀ δ > 0, ∀ᶠ n in atTop, Ratio (G n) (z n) δ
  short : ∃ (C : ℝ) (k : ℕ), ∀ᶠ n : ℕ in atTop, ∃ B : ℝ, 0 ≤ B ∧ 1 ≤ 2*(C*n^k) ∧
    (Fintype.card (V n):ℝ)^2 * B ≤ C*(n:ℝ)^k ∧ Short (G n) (z n) a B n

variable {a : ℝ}

theorem Analytic.pack (h : Analytic G z a)
    (ht : ∀ δ > 0, ∀ᶠ n in atTop, Tiny (G n) (z n) δ) (S : Set T) : PackingInput G z S a := by
  intro b hb hu F hf
  obtain ⟨C,k,hc⟩ := h.short
  refine ⟨C,k,?_⟩
  filter_upwards [h.ferromagnetic,h.mixing (b/2) (by positivity),hc,
    ht (b/32) (by positivity)] with n hk hm hh hn
  obtain ⟨B,hB,_,hv,hs⟩ := hh
  refine ⟨hk,hn,hm.pack hf hb,B,hB,hv,?_⟩
  intro p _ x y hp
  apply hs.test hB (q:=p) (fun v => dist_comm (z n v) p) _ hp
  simp only [radialTest,Bands.hi,Nat.cast_zero,zero_add,one_mul]
  linarith

theorem Analytic.plans (h : Analytic G z a)
    (ht : ∀ δ > 0, ∀ᶠ n in atTop, Tiny (G n) (z n) δ) (S : Set T) (r : ℝ) :
    LocalInput G z S r a := by
  intro F W R b δ _ hu hw
  obtain ⟨C,k,hc⟩ := h.short
  refine ⟨C,k,?_⟩
  filter_upwards [h.ferromagnetic,h.mixing δ hw.pos,hc,ht δ hw.pos] with n hk hm hh hn
  obtain ⟨B,hB,h₁,hv,hs⟩ := hh
  refine ⟨hk,hn,hm.plans hw,B,hB,h₁,hv,?_⟩
  intro j hj x y hp
  apply hs.test hB (q:=(W j.1).p) (fun _ => rfl) _ hp
  have hi := mem_range.mp (mem_filter.mp (mem_sigma.mp hj).2).1
  have hh : (j.2:ℝ)+1 ≤ (W j.1).M := by exact_mod_cast hi
  have hx := mul_le_mul_of_nonneg_right hh (W j.1).hpos.le
  rw [(W j.1).total] at hx
  simp only [Plan.test,Bands.hi]
  linarith [(W j.1).upos,hw.size j.1]

end IsingCost

#print axioms IsingCost.Local.all
#print axioms IsingCost.Test.loc
#print axioms IsingCost.Ratio.separated
#print axioms IsingCost.Ratio.plans
#print axioms IsingCost.Ratio.pack
#print axioms IsingCost.Short.test
#print axioms IsingCost.Analytic.pack
#print axioms IsingCost.Analytic.plans
