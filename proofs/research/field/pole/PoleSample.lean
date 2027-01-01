import PoleUniform
import PoleBridge

/-! The input uses a continuous dispersion near the origin and
no contour estimates. The size of the spectral window is determined
by compactness after a sufficiently small active region is selected. -/
noncomputable section
open Filter Metric Topology IsingBand WindingBand
namespace Pole
variable {X : Type*} [TopologicalSpace X] {G : X → ℂ → ℂ} {x : X}
  {Ω : X → ℝ} {m : ℝ} {p : Law}

def radial (m : ℝ) (Ω : X → ℝ) (y : X) : ℂ := Real.exp (Ω y-m)

def Sample (p : Law) (G : X → ℂ → ℂ) (Ω : X → ℝ) (x : X)
    (A B : Set X) {n : ℕ} [NeZero n] (D : Dispersion n) : Prop :=
  (0:Mom n) ∈ D.Q ∧ ∃ y : Mom n → X, y 0 = x ∧
    (∀ q ∈ D.Q, y q ∈ A ∧ D.ω q = Ω (y q)) ∧
    (∀ q, q ∉ D.Q → y q ∈ B) ∧
    (∀ q, ∀ j, eval q (p j) = jet (1-G (y q)) j)

structure Origin (m : ℝ) (G : X → ℂ → ℂ) (Ω : X → ℝ) (x : X) : Prop where
  mass : Ω x = m
  regular : ∀ y, GoodDisk G y
  normalized : ∀ y, G y 0 = 1
  root : LocalRoot G x (radial m Ω)
  free : ∀ y, y ≠ x → ∀ z ∈ closedBall (0:ℂ) 1, G y z ≠ 0

theorem Origin.minimum (H : Origin m G Ω x) {y : X}
    (hr : G y (radial m Ω y) = 0) : m ≤ Ω y := by
  by_cases he : y = x
  · exact le_of_eq (by rw [he,H.mass])
  by_contra! h
  have hz : radial m Ω y ∈ closedBall (0:ℂ) 1 := by
    rw [mem_closedBall,dist_zero_right,radial,Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le,Real.exp_le_one_iff]
    linarith
  exact H.free y he _ hz hr

theorem Origin.grid (H : Origin m G Ω x) (p : Law) :
    ∃ U ∈ 𝓝 x, ∀ A B : Set X, IsCompact A → IsCompact B → A ⊆ U → x ∉ B →
      ∃ γ : ℝ, 0 < γ ∧ ∀ᶠ C in atTop, ∀ δ ≤ γ, ∀ n, ∀ [NeZero n], ∀ D : Dispersion n,
        Sample p G Ω x A B D → GridData m δ C p D := by
  obtain ⟨R,hR,h⟩ := H.root.isolate (H.regular x)
  refine ⟨{y | Isolated G (radial m Ω) R y},h,?_⟩
  intro A B hA hB hs hx
  obtain ⟨S,hS,h'⟩ := uniform_inactive hB (fun y _ => H.regular y)
    (fun y hy => H.free y (by rintro rfl; contradiction))
  let γ := Real.log (min R S)
  have hg : 1 < min R S := lt_min hR hS
  refine ⟨γ,Real.log_pos hg,?_⟩
  filter_upwards [uniform_active hA hR (fun y hy => show Isolated G (radial m Ω) R y
    from hs hy), h'] with C hon hoff
  intro δ hd n _ D hd'
  obtain ⟨h0,y,hy,hon',hoff',hj⟩ := hd'
  have he : Real.exp δ ≤ min R S := (Real.exp_le_exp.mpr hd).trans_eq
    (Real.exp_log (zero_lt_one.trans hg))
  refine ⟨h0,(hon' 0 h0).2.trans (by rw [hy,H.mass]),?_,?_⟩
  · intro q hq
    rw [(hon' q hq).2]
    exact H.minimum (hon (y q) (hon' q hq).1).2.root
  · intro q
    have hn : (1-G (y q)) 0 = 0 := by simp [H.normalized]
    by_cases hq : q ∈ D.Q
    · obtain ⟨hmem,hω⟩ := hon' q hq
      obtain ⟨ha,hb⟩ := hon (y q) hmem
      refine ⟨1-G (y q),R,he.trans (min_le_left _ _),
        fun z hz => analyticAt_const.sub (ha z hz),hn,hj q,?_⟩
      rw [ite_eq_left hq,hω,sub_sub_cancel]
      exact hb
    · obtain ⟨ha,hb⟩ := hoff (y q) (hoff' q hq)
      refine ⟨1-G (y q),S,he.trans (min_le_right _ _),
        fun z hz => analyticAt_const.sub (ha z hz),hn,hj q,?_⟩
      rw [ite_eq_right hq,sub_sub_cancel]
      exact hb

end Pole
#print axioms Pole.Origin.minimum
#print axioms Pole.Origin.grid
