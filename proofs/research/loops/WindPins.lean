import WindBond

/-!
# Absolute shell TV under fixed pins implies relative bond mixing

All local tests first decompose into hard spin pins. An explicit metric
collar supplies the separator. The constant 1/12 is independent of how
unlikely any of the patterns are.
-/
open IsingCover IsingBuffer IsingCost Finset
open scoped Classical
noncomputable section
namespace IsingWind

variable {V E T : Type*} {G : Graph V E} {U W L S : V → Prop}
  [Fintype V] [Fintype E] [DecidableEq V]

def maskPin (U : V → Prop) (i x : Spin V) : ℝ := if readOn U x = i then 1 else 0

theorem moment_pins (G : Graph V E) {f : Spin V → ℝ} (hf : Depends U f) :
    G.moment f = ∑ i, f i * G.moment (maskPin U i) := by
  simp only [Graph.moment,Finset.mul_sum]
  rw [sum_comm]
  apply Fintype.sum_congr
  intro x
  have he : f (readOn U x) = f x := hf _ _ fun v h => by simp [readOn,splice,h]
  simp [maskPin,mul_ite,he,mul_comm]

theorem row_pins (G : Graph V E) {f : Spin V → ℝ} (hf : Depends U f) (s : Spin V) :
    row G S f s = ∑ i, f i * row G S (maskPin U i) s := by
  simp only [row,Finset.mul_sum]
  rw [sum_comm]
  apply Fintype.sum_congr
  intro x
  have he : f (readOn U x) = f x := hf _ _ fun v h => by simp [readOn,splice,h]
  by_cases h : readOn S x = s <;> simp [h,maskPin,mul_ite,he,mul_comm]

def discrepancy (G : Graph V E) (S : V → Prop) (f : Spin V → ℝ) :=
  ∑ s, |shell G S 1 s * G.moment f - row G S f s|

theorem tv_discrepancy {f : Spin V → ℝ} (hf : ∀ x, 0 ≤ f x) :
    discrepancy G S f = TV (shell G S 1) (shell G S f) * (2 * G.moment f) := by
  have hm := moment_nonneg hf G
  unfold discrepancy TV
  rw [← mul_assoc,div_mul_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  rw [Finset.sum_mul]
  apply Fintype.sum_congr
  intro s
  have he : shell G S f s * G.moment f = row G S f s := by
    rcases hm.eq_or_lt with h|h
    · have hh (x : Spin V) : G.weight x * f x = 0 := by
        apply le_antisymm _ (mul_nonneg (G.weight_pos _).le (hf _))
        exact (single_le_sum (f:=fun i => G.weight i * f i)
          (fun i _ => mul_nonneg (G.weight_pos _).le (hf _)) (mem_univ x)).trans_eq h.symm
      simp [row,hh,← h]
    exact div_mul_cancel₀ _ h.ne'
  rw [← abs_of_nonneg hm,← abs_mul,abs_of_nonneg hm,sub_mul,he]

theorem pin_transport {f : Spin V → ℝ} (hf : Depends U f)
    (hn : ∀ x, 0 ≤ f x) (hp : 0 < G.moment f)
    (ht : ∀ i, 0 < G.moment (maskPin U i) →
      TV (shell G S 1) (shell G S (maskPin U i)) ≤ 1/12) :
    TV (shell G S 1) (shell G S f) ≤ 1/12 := by
  apply le_of_mul_le_mul_right _ (show 0 < 2*G.moment f by positivity)
  rw [← tv_discrepancy hn]
  have he : discrepancy G S f ≤ ∑ i, f i * discrepancy G S (maskPin U i) := by
    unfold discrepancy
    simp only [Finset.mul_sum]
    rw [sum_comm]
    apply sum_le_sum
    intro s _
    rw [moment_pins G hf,row_pins G hf,Finset.mul_sum,← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans_eq ?_
    apply Fintype.sum_congr
    intro i
    rw [mul_left_comm,← mul_sub,abs_mul,abs_of_nonneg (hn i)]
  refine he.trans ?_
  rw [moment_pins G hf,Finset.mul_sum,Finset.mul_sum]
  apply sum_le_sum
  intro i _
  have h₀ : ∀ x, 0 ≤ maskPin U i x := by intro x; unfold maskPin; split <;> norm_num
  rw [tv_discrepancy h₀,mul_left_comm 2 (f i),mul_left_comm (1/12:ℝ) (f i)]
  apply mul_le_mul_of_nonneg_left _ (hn _)
  rcases (moment_nonneg h₀ G).eq_or_lt with h|h
  · simp [← h]
  exact mul_le_mul_of_nonneg_right (ht i h) (by positivity)

variable [MetricSpace T] {z : V → T} {δ : ℝ}

/-- Conditional spin law on a distant set of sites, with arbitrary
hard pins. Only ordinary TV convergence to a small constant is needed. -/
def PinMix (G : Graph V E) (z : V → T) (δ : ℝ) :=
  ∀ U S : V → Prop, (∀ x, U x → ∀ y, S y → δ < dist (z x) (z y)) →
    ∀ i, 0 < G.moment (maskPin U i) →
      TV (shell G S 1) (shell G S (maskPin U i)) ≤ 1/12

omit [Fintype V] [Fintype E] [DecidableEq V] in
theorem separator (hd : 0 < δ) (ht : Tiny G z (δ/8))
    (hw : ∀ x, U x → ∀ y, W y → δ < dist (z x) (z y)) :
    ∃ L S, Separator G U W L S ∧
      ∀ x, U x ∨ W x → ∀ y, S y → δ/4 < dist (z x) (z y) := by
  let A := fun (r : ℝ) (x : V) => ∃ y, U y ∧ dist (z y) (z x) < r
  let L := A (δ/2)
  let S := fun x => L x ∧ ¬ A (δ/3) x
  have hL (x : V) (hx : U x) : L x := ⟨x,hx,by simp; linarith⟩
  have hW (x : V) (hx : W x) : ¬ L x := by
    rintro ⟨y,hy,hh⟩
    linarith [hw y hy x hx]
  have hs (x y : V) (hx : L x) (hy : ¬ L y) (hxy : dist (z x) (z y) ≤ δ/8) : S x := by
    refine ⟨hx,?_⟩
    rintro ⟨p,hp,he⟩
    exact hy ⟨p,hp,by linarith [dist_triangle (z p) (z x) (z y)]⟩
  refine ⟨L,S,⟨hL,hW,?_⟩,?_⟩
  · intro e
    by_cases hx : L (G.src e) <;> by_cases hy : L (G.dst e)
    · exact .inl (iff_of_true hx hy)
    · exact .inr (.inl (hs _ _ hx hy (ht e)))
    · exact .inr (.inr (hs _ _ hy hx (by rw [dist_comm]; exact ht e)))
    · exact .inl (iff_of_false hx hy)
  rintro x (hx|hx) y ⟨⟨p,hp,he⟩,hn⟩
  · exact lt_of_not_ge fun h => hn ⟨x,hx,by linarith⟩
  linarith [hw p hp x hx,dist_triangle_right (z p) (z x) (z y)]

variable [DecidableEq E]
theorem ratio (hk : ∀ e, 0 ≤ G.K e) (hd : 0 < δ) (ht : Tiny G z (δ/8))
    (hm : PinMix G z (δ/4)) : Ratio G z δ := by
  intro U W hw A B ha hb
  obtain ⟨L,S,hs,he⟩ := separator hd ht hw
  have hd' (i : V) (hi : U i) (hj : W i) : False := by
    have he := hw i hi i hj
    rw [dist_self] at he
    linarith
  exact bond_upper hk ha hb hd' (shell_upper hs
    (fun _ hf hn hp => pin_transport hf hn hp (hm _ _ he)))

end IsingWind

#print axioms IsingWind.moment_pins
#print axioms IsingWind.row_pins
#print axioms IsingWind.tv_discrepancy
#print axioms IsingWind.pin_transport
#print axioms IsingWind.separator
#print axioms IsingWind.ratio
