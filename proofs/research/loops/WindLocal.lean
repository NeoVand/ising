import CostUpper

/-!
# Short lifted connections with a specified character

On an embedded ball, every occupied path joining the endpoints of a short
lift has its prescribed parity. The probability loss from restricting to
that ball is at most the sum of half-covariances to a finite annulus.
-/

open IsingCover IsingCover.Periodic IsingCost IsingTower Finset Metric
open scoped Classical
noncomputable section
namespace IsingWind

section Ball
variable {V E T : Type*} [MetricSpace T] (G : Graph V E) (z : V → T) (u : V) (r : ℝ)

def inside : Spin V := fun x => decide (dist (z x) (z u) < r)
def patch := G.onDis (inside z u r)

theorem internal : G.Internal (patch G z u r) (inside z u r) := by
  intro e he
  simp only [patch,Graph.onDis,Bool.and_eq_true] at he
  rw [he.1,he.2]

variable [Fintype V]

def rim : Finset V := univ.filter (fun x => r ≤ dist (z x) (z u) ∧ dist (z x) (z u) ≤ 2*r)

theorem boundary (ht : Tiny G z r) : G.Boundary (patch G z u r) (inside z u r) (rim z u r) := by
  intro e he hi
  have hd := abs_le.mp ((abs_dist_sub_le _ _ (z u)).trans (ht e))
  simp only [patch,Graph.onDis,inside,Bool.and_eq_false_imp,decide_eq_true_eq,
    decide_eq_false_iff_not,not_lt] at he
  simp only [inside,decide_eq_true_eq] at hi
  simp only [rim,mem_filter,mem_univ,true_and]
  rcases hi with hx|hy
  · exact .inr ⟨he hx,by linarith⟩
  · exact .inl ⟨le_of_not_gt (fun hx => hy.not_ge (he hx)),by linarith⟩

variable [Fintype E] [DecidableEq V] [DecidableEq E]

theorem confined (hK : ∀ e, 0 ≤ G.K e) (ht : Tiny G z r) (hr : 0 < r)
    {a B : ℝ} {n : ℕ} (ha : r ≤ a) (hb : 0 ≤ B) (hc : Short G z a B n)
    {v : V} (huv : u ≠ v) :
    G.covariance u v / 2 - (Fintype.card V:ℝ)^2 * B * scale r n ≤
      G.confined (patch G z u r) u v := by
  have hu : u ∉ rim z u r := by simp [rim,hr.not_ge]
  have hp := G.confined_lower hK (boundary G z u r ht) (internal G z u r)
    (by simp [inside,hr]) hu huv
  refine le_trans (sub_le_sub_left ?_ _) hp
  have hx (x : V) (h : x ∈ rim z u r) : G.covariance u x / 2 ≤ B * scale r n := by
    obtain ⟨h₁,h₂⟩ := (mem_filter.mp h).2
    rw [dist_comm] at h₁ h₂
    exact (hc u x (fun he => hu (he.symm ▸ h)) (by linarith)).trans
      (mul_le_mul_of_nonneg_left (scale_anti h₁ n) hb)
  refine (sum_le_card_nsmul _ _ _ hx).trans ?_
  rw [nsmul_eq_mul,← mul_assoc]
  have hle : ((rim z u r).card:ℝ) ≤ (Fintype.card V:ℝ)^2 := by
    have h₁ : ((rim z u r).card:ℝ) ≤ Fintype.card V := by exact_mod_cast card_le_univ _
    have h₂ : (1:ℝ) ≤ Fintype.card V := by
      have : Nonempty V := ⟨u⟩
      exact_mod_cast Fintype.card_pos (α:=V)
    exact h₁.trans (by nlinarith)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hle hb) (scale_pos _ _).le

end Ball

variable {A B T J H : Type*} [NormedAddCommGroup A] [AddCommGroup B] [MetricSpace T]
  [AddCommGroup H] {Λ : AddSubgroup A} {Γ : AddSubgroup B} {D : Deck Λ T H}
  {ι : B →+ A} {d : J → B} {z : B ⧸ Γ → T} {K : J → ℝ} {h : ℝ} {r : ℝ}

def Faithful (Γ : AddSubgroup B) (ι : B →+ A) (m : ℝ) :=
  ∀ b ∈ Γ, b ≠ 0 → m ≤ ‖ι b‖

theorem unique_lift (hf : Faithful Γ ι D.m) (hr : 3*r < D.m)
    {x y b : B} (hx : ‖ι x-ι b‖ < r) (hy : ‖ι y-ι b‖ < r)
    (he : proj Γ x = proj Γ y) : x = y := by
  by_contra hn
  have hu := hf _ ((proj_eq Γ).mp he) (sub_ne_zero.mpr hn)
  rw [map_sub] at hu
  have ht := dist_triangle_right (ι x) (ι y) (ι b)
  simp only [dist_eq_norm] at ht
  linarith [D.pos]

theorem prescribed (c : Character Γ)
    (hf : Faithful Γ ι D.m) (hz : ∀ x, z (proj Γ x) = D.Q.π (ι x))
    (hr : 0 < r) (hs : 3*r < D.m) (hm : ∀ i, ‖ι (d i)‖ ≤ r)
    {x y : B} (hy : ‖ι y-ι x‖ < r) {ω : Mask ((B ⧸ Γ) × J)}
    (hp : (lattice Γ d K h).Linked
      (ω ⊓ patch (lattice Γ d K h) z (proj Γ x) r) (proj Γ x) (proj Γ y)) :
    (lattice Γ d K h).Walk (c.seam d) ω (proj Γ x) (proj Γ y) (xor (c.sheet x) (c.sheet y)) := by
  let G := lattice Γ d K h
  let σ := ω ⊓ patch G z (proj Γ x) r
  obtain ⟨_,p⟩ := hp
  obtain ⟨b,q⟩ := p.relabel (c.seam d)
  obtain ⟨w,hw,walk,hsign⟩ := (c.lift_walk q).1 x rfl
  have hu : Deck.Sheets Λ {ι x} r := by
    rintro u (rfl : u = ι x) v (rfl : v = ι x) l hl
    simp only [sub_self,zero_sub,norm_neg] at hl
    by_contra hne
    linarith [D.systole l hne]
  have hv (w : B) (hw : dist (z (proj Γ w)) (z (proj Γ x)) < r) :
      Deck.InSheet Λ {ι x} r (ι w) := by
    rw [hz,hz] at hw
    exact D.in_sheet (mem_thickening_iff.mpr ⟨_,⟨ι x,rfl,rfl⟩,hw⟩)
  have he (b : B) (i : J) (he : σ (proj Γ b,i) = true) :
      Deck.InSheet Λ {ι x} r (ι b) ∧ Deck.InSheet Λ {ι x} r (ι (b+d i)) := by
    have he' := Bool.le_iff_imp.mp ((show σ ≤ patch G z (proj Γ x) r from inf_le_right) _) he
    simp only [patch,Graph.onDis,inside,G,lattice,Bool.and_eq_true,decide_eq_true_eq] at he'
    exact ⟨hv _ he'.1,hv _ (by rw [map_add]; exact he'.2)⟩
  obtain ⟨_,(rfl : _ = ι x),hw'⟩ := (hu.path hm he walk 0).mp
    (show Deck.CloseTo {ι x} r (ι x-(↑(0:Λ):A)) from ⟨_,rfl,by simp; exact hr⟩)
  simp only [AddSubgroup.coe_zero,sub_zero] at hw'
  have hwy := unique_lift hf hs hw' hy hw
  rw [hwy] at hsign
  rw [hsign]
  exact q.enlarge inf_le_left

variable [Fintype (B ⧸ Γ)] [Fintype J] [DecidableEq (B ⧸ Γ)] [DecidableEq J]

def signed (Γ : AddSubgroup B) [Fintype (B ⧸ Γ)] [DecidableEq (B ⧸ Γ)] (d : J → B) (K : J → ℝ) (h : ℝ)
    (c : Character Γ) (x y : B) :=
  (lattice Γ d K h).pathProb (c.seam d) (proj Γ x) (proj Γ y) (xor (c.sheet x) (c.sheet y))

theorem signed_lower (c : Character Γ)
    (hf : Faithful Γ ι D.m) (hz : ∀ x, z (proj Γ x) = D.Q.π (ι x))
    (hr : 0 < r) (hs : 3*r < D.m) (hm : ∀ i, ‖ι (d i)‖ ≤ r)
    (hK : ∀ e, 0 ≤ (lattice Γ d K h).K e) (ht : Tiny (lattice Γ d K h) z r)
    {a c₀ : ℝ} {n : ℕ} (ha : r ≤ a) (hb : 0 ≤ c₀)
    (hc : Short (lattice Γ d K h) z a c₀ n) {x y : B}
    (hy : ‖ι y-ι x‖ < r) (hne : x ≠ y) :
    (lattice Γ d K h).covariance (proj Γ x) (proj Γ y) / 2 -
      (Fintype.card (B ⧸ Γ):ℝ)^2 * c₀ * scale r n ≤ signed Γ d K h c x y := by
  have huv : proj Γ x ≠ proj Γ y :=
    fun he => hne (unique_lift hf hs (by simpa using hr : ‖ι x-ι x‖ < r) hy he)
  refine (confined _ _ _ _ hK ht hr ha hb hc huv).trans ?_
  apply (lattice Γ d K h).prob_mono hK
  intro ω hp
  exact prescribed c hf hz hr hs hm hy hp

end IsingWind

#print axioms IsingWind.boundary
#print axioms IsingWind.confined
#print axioms IsingWind.unique_lift
#print axioms IsingWind.prescribed
#print axioms IsingWind.signed_lower
