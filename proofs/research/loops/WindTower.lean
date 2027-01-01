import WindBulk

/-!
# From lattice winding to pressure drops and the bulk exponent

A Stage packages geometric data for a genuine index-two refinement.
The pressure identity is deduced, including the volume denominator.
Three stages whose kernels end at the doubled period lattice suffice
to pass from the finite laws to the bulk excess.
-/
open IsingCover IsingCover.Periodic IsingCost IsingTower Filter TopologicalSpace
open scoped Classical Topology
noncomputable section
namespace IsingWind

variable {B J : Type*} [AddCommGroup B] [Fintype J] [DecidableEq J]

def pressure (Γ : AddSubgroup B) [Fintype (B ⧸ Γ)] [DecidableEq (B ⧸ Γ)]
    (d : J → B) (K : J → ℝ) (h : ℝ) := (lattice Γ d K h).pressure

theorem finite_step {Γ Γ' : AddSubgroup B} [Fintype (B ⧸ Γ)] [DecidableEq (B ⧸ Γ)]
    [Fintype (B ⧸ Γ')] [DecidableEq (B ⧸ Γ')] (c : Character Γ) (hk : c.kernel = Γ')
    (d : J → B) (K : J → ℝ) (h : ℝ) :
    pressure Γ d K h - pressure Γ' d K h =
      loss ((lattice Γ d K h).prob (c.Winding d)) / (2 * (Fintype.card (B ⧸ Γ):ℝ)) := by
  subst Γ'
  exact c.tower d K h

variable {Γ Γ' : ℕ → AddSubgroup B} {d : J → B} {K : J → ℝ} {h : ℝ}
  [∀ n, Fintype (B ⧸ Γ n)] [∀ n, DecidableEq (B ⧸ Γ n)] {C : Bulk B} {v : B}

/-- Different stages may have different ambient period groups and tori.
The physical bulk data, lattice steps, coupling and field stay fixed. -/
inductive Stage (C : Bulk B) (d : J → B) (K : J → ℝ) (h : ℝ)
    (Γ Γ' : ℕ → AddSubgroup B) [∀ n, Fintype (B ⧸ Γ n)] [∀ n, DecidableEq (B ⧸ Γ n)]
    (v : B) : Prop where
  | mk {A T H : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [MetricSpace T] [CompactSpace T]
      [AddCommGroup H] [Fintype H] {Λ : AddSubgroup A} {D : Deck Λ T H}
      (M : Mesh D Γ d) (c : ∀ n, Character (Γ n)) (P : Λ → Prop) (V : ℝ)
      (scaling : Scaling M C V) (localSpin : LocalSpin M K h C)
      (compatible : ∀ᶠ n in atTop, Matches D (M.ι n) (c n) P)
      (minimal : ∀ t, P t → C.ξ v ≤ ‖(t:A)‖)
      (odd : ∀ᶠ n in atTop, n • v ∈ Γ n ∧ (c n).bit (n • v) = true)
      (kernel : ∀ᶠ n in atTop, (c n).kernel = Γ' n)
      (positive : 0 < C.ξ v) : Stage C d K h Γ Γ' v

omit [DecidableEq J] in
theorem Stage.positive (s : Stage C d K h Γ Γ' v) : 0 < C.ξ v := by
  cases s
  assumption

theorem Stage.drop [∀ n, Fintype (B ⧸ Γ' n)] [∀ n, DecidableEq (B ⧸ Γ' n)]
    (s : Stage C d K h Γ Γ' v) :
    Rate (fun n => pressure (Γ n) d K h - pressure (Γ' n) d K h) (C.ξ v) := by
  cases s with
  | @mk A T H _ _ _ _ _ _ Λ D M c P V hs hi hc hm ho hk hp =>
    obtain ⟨a,ha⟩ := hi.analytic hs
    have hcard : Fintype.card H ≤ 2^(Fintype.card H) := (Nat.lt_two_pow_self).le
    have hw := signature M K h ha hi.field hs.faithful hc hcard hm ho
      (hs.shrink v) (hi.axis hs v)
    have hV := hs.volume
    have hr := hw.cover hp (B:=2*V) (by positivity)
    have he : ∀ᶠ n in atTop, pressure (Γ n) d K h - pressure (Γ' n) d K h =
        loss (probability Γ d K h c n) / (2*V*n^3) := by
      filter_upwards [hk,hs.count] with n hn ht
      rw [finite_step (c n) hn,ht,← mul_assoc]
      rfl
    constructor
    · intro b hb
      filter_upwards [he,hr.1 b hb] with n hn ht
      exact hn.trans_le ht
    · intro b hb
      filter_upwards [he,hr.2 b hb] with n hn ht
      exact ht.trans_eq hn.symm

variable {Γ₁ Γ₂ : ℕ → AddSubgroup B} [∀ n, Fintype (B ⧸ Γ₁ n)]
  [∀ n, DecidableEq (B ⧸ Γ₁ n)] [∀ n, Fintype (B ⧸ Γ₂ n)] [∀ n, DecidableEq (B ⧸ Γ₂ n)]
  {v₁ v₂ : B} {P : ℝ}

theorem excess_rate
    (s : Stage C d K h Γ Γ₁ v) (s₁ : Stage C d K h Γ₁ Γ₂ v₁)
    (s₂ : Stage C d K h Γ₂ (fun n => Γ (2*n)) v₂)
    (hl : Tendsto (fun n => pressure (Γ n) d K h) atTop (𝓝 P)) :
    Rate (fun n => pressure (Γ n) d K h - P) (min (min (C.ξ v) (C.ξ v₁)) (C.ξ v₂)) := by
  let p := fun n => pressure (Γ n) d K h
  let p₁ := fun n => pressure (Γ₁ n) d K h
  let p₂ := fun n => pressure (Γ₂ n) d K h
  have h₂ : Rate (fun n => p₂ n - p (2*n)) (C.ξ v₂) := by
    let : ∀ n, Fintype (B ⧸ (fun n => Γ (2*n)) n) := fun n => inferInstanceAs (Fintype (B ⧸ Γ (2*n)))
    let : ∀ n, DecidableEq (B ⧸ (fun n => Γ (2*n)) n) := fun n => inferInstanceAs (DecidableEq (B ⧸ Γ (2*n)))
    exact s₂.drop
  apply telescope hl (lt_min (lt_min s.positive s₁.positive) s₂.positive)
  have hh := (s.drop.add s₁.drop).add h₂
  have he : (fun n => p n - p (2*n)) =
      (fun n => (p n - p₁ n + (p₁ n - p₂ n)) + (p₂ n - p (2*n))) := by
    funext n
    ring
  rw [he]
  exact hh

theorem excess_limit
    (s : Stage C d K h Γ Γ₁ v) (s₁ : Stage C d K h Γ₁ Γ₂ v₁)
    (s₂ : Stage C d K h Γ₂ (fun n => Γ (2*n)) v₂)
    (hl : Tendsto (fun n => pressure (Γ n) d K h) atTop (𝓝 P)) :
    Tendsto (fun n : ℕ => -Real.log (pressure (Γ n) d K h - P) / n)
      atTop (𝓝 (min (min (C.ξ v) (C.ξ v₁)) (C.ξ v₂))) :=
  (excess_rate s s₁ s₂ hl).limit

end IsingWind

#print axioms IsingWind.finite_step
#print axioms IsingWind.Stage.positive
#print axioms IsingWind.Stage.drop
#print axioms IsingWind.excess_rate
#print axioms IsingWind.excess_limit
