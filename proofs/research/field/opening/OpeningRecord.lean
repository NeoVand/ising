import OpeningCharge

/-! Fixed-record form of the source-opening estimate (G6).
The output sum only contains connected configurations with the two
prescribed sources. -/
noncomputable section
open IsingCover IsingCover.Graph FieldParity Finset Real
open scoped Classical
namespace Opening

variable {V E : Type*} [Fintype E] [Fintype V] [DecidableEq V]

structure Record (G : Graph V E) (I : Finset (StateOn E)) (f h : Mask E) (u v : V) : Prop where
  separate : Separate f h
  anchor : Anchored G h u v
  common : ∀ b ∈ I, ∀ d ∈ I, Same f b d
  spans : ∀ b ∈ I, Spans G b u
  closed : ∀ b ∈ I, Closed G b
  flux : ∀ b ∈ I, signal (meet (odd b) f) ≠ 1
  paths : ∀ b ∈ I, Routes G b f h u v

def Legal (mask : Mask E) (b : StateOn E) := ∀ e, mask e = true → b e = none

def target (G : Graph V E) (u v : V) (mask : Mask E) (F : Finset V → Prop) :=
  univ.filter fun d : StateOn E => Spans G d u ∧
    Parity G (asConfig d) (signs {u} {v}) ∧ Legal mask d ∧ F (body G d u)

variable {G : Graph V E} {I : Finset (StateOn E)} {f h : Mask E} {u v : V}
    {τ σ : Finset V → ℝ} {D L κ : ℝ} {F : Finset V → Prop}

theorem Record.repair (H : Record G I f h u v) :
    ∃ q, ∀ b ∈ I, Output G b (splice b f h q) h u v := by
  rcases I.eq_empty_or_nonempty with hi|⟨d,hd⟩
  · exact ⟨fun _ => false, by simp [hi]⟩
  obtain ⟨q,_,hh⟩ := fixed_correction H.separate (H.closed d hd) (H.flux d hd) (H.paths d hd)
  exact ⟨q,fun b hb => output_of_parity H.anchor H.separate (H.spans b hb) (H.paths b hb)
    (hh b (H.common b hb d hd) (H.closed b hb))⟩

/-- Only the old-to-bulk comparison and singleton deletion cost are
external inputs for the two exterior factors. -/
structure Exterior (τ σ : Finset V → ℝ) (D L : ℝ) (A : Finset V) : Prop where
  positive : 0 ≤ τ A
  price : 0 ≤ D
  mono : 1 ≤ L
  nonneg : ∀ C, 0 ≤ σ C
  compare : τ A ≤ D * σ A
  add_site : ∀ C x, σ C ≤ L * σ (insert x C)

omit [Fintype E] [Fintype V] in
theorem Exterior.reduce {A C : Finset V} (H : Exterior τ σ D L A) (hac : A ⊆ C)
    {j : ℕ} (hc : C.card ≤ A.card+j) :
    τ A ^ 2 ≤ (D * L^j)^2 * σ C ^2 := by
  have hl : 0 ≤ L := zero_le_one.trans H.mono
  have hi (s : Finset V) : σ A ≤ L^s.card * σ (s ∪ A) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert x s hx ih =>
      rw [card_insert_of_notMem hx,pow_succ,insert_union, mul_assoc]
      exact ih.trans (mul_le_mul_of_nonneg_left (H.add_site _ _) (pow_nonneg hl _))
  have hn := hi (C \ A)
  rw [sdiff_union_of_subset hac,card_sdiff_of_subset hac] at hn
  have hf : σ A ≤ L^j * σ C := hn.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ H.mono (by omega)) (H.nonneg _))
  rw [← mul_pow,mul_assoc]
  exact pow_le_pow_left₀ H.positive (H.compare.trans (mul_le_mul_of_nonneg_left hf H.price)) _

theorem Record.bound (H : Record G I f h u v) (hk : 0 < κ)
    {blocked : Mask E} (hh : Separate blocked h)
    (hv : ∀ b ∈ I, ∀ e, blocked e = true → f e = false → b e = none)
    (ht : ∀ b ∈ I, Exterior τ σ D L (body G b u))
    (hF : ∀ b ∈ I, ∀ C, body G b u ⊆ C → Hull G (sites h) (body G b u) C → F C) :
    (∑ b ∈ I, weight G κ τ u b) ≤
      price κ^(sites f).card * D^2 * (4 * price κ * L^2)^(sites h).card *
      ∑ d ∈ target G u v blocked F, weight G κ σ u d := by
  obtain ⟨q,hq⟩ := H.repair
  have ho : ∀ b ∈ I, splice b f h q ∈ target G u v blocked F := by
    intro b hb
    have h := hq b hb
    refine mem_filter.mpr ⟨mem_univ _,h.connected,h.parity,?_,hF b hb _ h.sub h.growth⟩
    intro e he
    cases hf : f e
    · simp [splice,hf,hh e he,hv b hb e he hf]
    · simp [splice,hf]
  have hs := splice_sum (Y := weight G κ σ u) (weight_nonneg hk σ) H.common ho
  let c := price κ^(sites f).card * D^2 * (2 * price κ * L^2)^(sites h).card
  have hc : 0 ≤ c := by
    have hp : 0 ≤ price κ := zero_le_one.trans (price_ge hk)
    unfold c
    positivity
  calc
    _ ≤ ∑ b ∈ I, c * weight G κ σ u (splice b f h q) := by
      apply sum_le_sum
      intro b hb
      have h := hq b hb
      exact weight_bound hk h.growth ((ht b hb).reduce h.sub h.growth.card)
    _ = c * ∑ b ∈ I, weight G κ σ u (splice b f h q) := (mul_sum _ _ _).symm
    _ ≤ _ := by
      apply (mul_le_mul_of_nonneg_left hs hc).trans
      rw [← mul_assoc]
      dsimp only [c]
      rw [mul_assoc (price κ ^ _ * _), ← mul_pow]
      exact le_of_eq (by ring_nf)

end Opening
#print axioms Opening.Record.repair
#print axioms Opening.Exterior.reduce
#print axioms Opening.Record.bound
