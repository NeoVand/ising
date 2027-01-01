import WindTower

/-!
# The three character minima give the shortest period of the original lattice

A vector shorter than an odd minimum must pass through the corresponding
kernel. A shortest nonzero vector cannot pass all three tests, since
it would then be twice a vector in the original period lattice.
-/
open IsingCover IsingCover.Periodic IsingCost IsingTower Filter
open scoped Classical Topology
noncomputable section
namespace IsingWind

variable {B J : Type*} [AddCommGroup B] [Fintype J]
  {Γ Γ' : ℕ → AddSubgroup B} {d : J → B} {K : J → ℝ} {h : ℝ}
  [∀ n, Fintype (B ⧸ Γ n)] [∀ n, DecidableEq (B ⧸ Γ n)] {C : Bulk B} {v w : B}

theorem Stage.member (s : Stage C d K h Γ Γ' v) :
    v ≠ 0 ∧ ∀ᶠ n in atTop, n • v ∈ Γ n := by
  cases s with
  | mk _ _ _ _ _ _ _ _ ho _ _ =>
    refine ⟨fun h => ?_,ho.mono fun _ h => h.1⟩
    exact no_torsion ho (Nat.succ_pos 0) (by simp [h])

theorem Stage.back (s : Stage C d K h Γ Γ' v)
    (hm : ∀ᶠ n in atTop, n • w ∈ Γ' n) : ∀ᶠ n in atTop, n • w ∈ Γ n := by
  cases s with
  | mk _ _ _ _ _ _ _ _ _ hk _ =>
    filter_upwards [hm,hk] with n hn he
    rw [← he] at hn
    exact hn.1

theorem norm_multiple {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    (n : ℕ) (x : A) : ‖n • x‖ = (n:ℝ)*‖x‖ := by
  rw [← Nat.cast_smul_eq_nsmul ℝ,norm_smul,Real.norm_natCast]

theorem Stage.passes (s : Stage C d K h Γ Γ' v) (hshort : C.ξ w < C.ξ v)
    (hm : ∀ᶠ n in atTop, n • w ∈ Γ n) : ∀ᶠ n in atTop, n • w ∈ Γ' n := by
  cases s with
  | mk M c _ _ hs _ hc hl _ hk _ =>
    filter_upwards [hm,hk,hc,hs.norm] with n hn he ht hnorm
    rw [← he]
    refine ⟨hn,?_⟩
    by_contra! hh
    obtain ⟨l,hl',_,hp⟩ := ht _ hn (Bool.eq_true_of_not_eq_false hh)
    have hu := hl _ (hp _ rfl)
    rw [← hl',map_nsmul,norm_multiple,mul_comm,hnorm] at hu
    exact hshort.not_ge hu

theorem Stage.double (s : Stage C d K h Γ Γ' v) (u : B) :
    C.ξ ((2:ℕ) • u) = 2*C.ξ u := by
  cases s with
  | mk M _ _ _ hs _ _ _ _ _ _ =>
    obtain ⟨n,hn⟩ := hs.norm.exists
    rw [← hn,← hn,map_nsmul,norm_multiple,Nat.cast_ofNat,mul_assoc]

/-- An actual homothetic sequence of period lattices. The law is
required only eventually, so the zero index is immaterial. -/
def Dilates (Γ : ℕ → AddSubgroup B) (Δ : AddSubgroup B) :=
  ∀ᶠ n in atTop, ∀ w : B, w ∈ Γ n ↔ ∃ u ∈ Δ, w = n • u

def Free (B : Type*) [AddCommGroup B] :=
  ∀ n : ℕ, 0 < n → Function.Injective (fun w : B => n • w)

variable {Δ : AddSubgroup B}

omit [∀ n, Fintype (B ⧸ Γ n)] [∀ n, DecidableEq (B ⧸ Γ n)] in
theorem Dilates.period (hs : Dilates Γ Δ) (hf : Free B)
    (hm : ∀ᶠ n in atTop, n • w ∈ Γ n) : w ∈ Δ := by
  obtain ⟨n,h₁,h₂,h₃⟩ := (hs.and (hm.and (eventually_gt_atTop (0:ℕ)))).exists
  obtain ⟨u,hu,he⟩ := (h₁ _).mp h₂
  exact (hf n h₃ he).symm ▸ hu

variable {Γ₁ Γ₂ : ℕ → AddSubgroup B} [∀ n, Fintype (B ⧸ Γ₁ n)]
  [∀ n, DecidableEq (B ⧸ Γ₁ n)] [∀ n, Fintype (B ⧸ Γ₂ n)] [∀ n, DecidableEq (B ⧸ Γ₂ n)]
  {v₁ v₂ : B} {P : ℝ}

theorem shortest
    (s : Stage C d K h Γ Γ₁ v) (s₁ : Stage C d K h Γ₁ Γ₂ v₁)
    (s₂ : Stage C d K h Γ₂ (fun n => Γ (2*n)) v₂)
    (hs : Dilates Γ Δ) (hf : Free B)
    (hw : w ∈ Δ) (hp : 0 < C.ξ w) (hn : w ≠ 0)
    (hmin : ∀ x ∈ Δ, x ≠ 0 → C.ξ w ≤ C.ξ x) :
    min (min (C.ξ v) (C.ξ v₁)) (C.ξ v₂) = C.ξ w := by
  refine le_antisymm ?_ (le_min (le_min
    (hmin v (hs.period hf s.member.2) s.member.1)
    (hmin v₁ (hs.period hf (s.back s₁.member.2)) s₁.member.1))
    (hmin v₂ (hs.period hf (s.back (s₁.back s₂.member.2))) s₂.member.1))
  by_contra! he
  obtain ⟨⟨h₀,h₁⟩,h₂⟩ := (lt_min_iff.mp he).imp_left lt_min_iff.mp
  have hm : ∀ᶠ n in atTop, n • w ∈ Γ n :=
    hs.mono (fun _ hu => (hu _).mpr ⟨w,hw,rfl⟩)
  have hk := s₂.passes h₂ (s₁.passes h₁ (s.passes h₀ hm))
  have hd : Tendsto (fun n : ℕ => 2*n) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_mul_of_pos_left n (by decide : 0 < 2)) tendsto_id
  obtain ⟨n,h₃,h₄,h₅⟩ := (hk.and ((hd.eventually hs).and (eventually_gt_atTop (0:ℕ)))).exists
  obtain ⟨u,hu,hx⟩ := (h₄ _).mp h₃
  rw [Nat.mul_comm,mul_smul] at hx
  have hwu : w = (2:ℕ) • u := hf n h₅ hx
  have hu' : u ≠ 0 := by rintro rfl; simp [hn] at hwu
  have huv := s.double u
  rw [← hwu] at huv
  linarith [hmin u hu hu']

theorem shape [DecidableEq J]
    (s : Stage C d K h Γ Γ₁ v) (s₁ : Stage C d K h Γ₁ Γ₂ v₁)
    (s₂ : Stage C d K h Γ₂ (fun n => Γ (2*n)) v₂)
    (hs : Dilates Γ Δ) (hf : Free B)
    (hw : w ∈ Δ) (hp : 0 < C.ξ w) (hn : w ≠ 0)
    (hmin : ∀ x ∈ Δ, x ≠ 0 → C.ξ w ≤ C.ξ x)
    (hl : Tendsto (fun n => pressure (Γ n) d K h) atTop (𝓝 P)) :
    Tendsto (fun n : ℕ => -Real.log (pressure (Γ n) d K h - P) / n)
      atTop (𝓝 (C.ξ w)) := by
  have h := excess_limit s s₁ s₂ hl
  rwa [shortest s s₁ s₂ hs hf hw hp hn hmin] at h

end IsingWind

#print axioms IsingWind.Stage.member
#print axioms IsingWind.Stage.back
#print axioms IsingWind.Stage.passes
#print axioms IsingWind.Stage.double
#print axioms IsingWind.Dilates.period
#print axioms IsingWind.shortest
#print axioms IsingWind.shape
