import StrictBuffer

/-! Transfer the new deterministic bound to actual winding probabilities
with the partition and local estimates of CostJoin and CostUpper. -/
open IsingCover IsingCover.Periodic Metric Finset Filter IsingTower TopologicalSpace
open scoped Classical
noncomputable section
namespace IsingCost

variable {A B T H J : Type*} [NormedAddCommGroup A] [AddCommGroup B] [MetricSpace T]
  [AddCommGroup H] {Λ Δ : AddSubgroup A} [Fintype H]

namespace Deck
theorem buffer_plan {D : Deck Λ T H} {P : Λ → Prop} {r ρ a₀ L : ℝ}
    (hr : 0 < r) (hρ : 0 < ρ) (ha₀ : 0 < a₀)
    {k : ℕ} (hk : Fintype.card H ≤ 2^k) (hm : ∀ t, P t → L ≤ ‖(t:A)‖)
    {m : ℝ} (hΛ : Λ ≤ Δ) (hs : ∀ w ∈ Δ, w ≠ 0 → m ≤ ‖w‖) (hL : L+65*ρ < 2*m) :
    ∃ η > 0, ∀ S : Set T, D.Limit B J S P → Nets S → IsCompact S →
      HasArm S r → HasArm S ρ → (¬ Buffered D.Q Δ P L ρ (3*ρ) S) →
      ∃ (F : Finset (Set T)) (W : F → Plan T) (R : F → Set T) (a δ : ℝ),
        0 < a ∧ a ≤ a₀ ∧ Plan.Partition W S R a r δ ∧ L + η < Plan.totalCost W := by
  obtain ⟨γ,hγ,hg⟩ := Charts.buffer_gain (T:=T) hΛ hs hρ hL P hm
  refine ⟨γ/4,by positivity,?_⟩
  intro S hl N hs harma harm hp
  let a := min (min (D.m/10) (r/2)) (min (min a₀ (ρ/2)) (γ/(2*(k+1))))
  have hpos := D.pos
  have ha : 0 < a := by unfold a; positivity
  have ha₁ : a < D.m/5 := (min_le_of_left_le (min_le_left _ _)).trans_lt (by linarith)
  have ha₂ : a < r := (min_le_of_left_le (min_le_right _ _)).trans_lt (by linarith)
  have ha₃ : a ≤ a₀ := min_le_of_right_le (min_le_of_left_le (min_le_left _ _))
  have ha₄ : a ≤ γ/(2*(k+1)) := min_le_of_right_le (min_le_right _ _)
  have ha₅ : a ≤ ρ/2 := min_le_of_right_le (min_le_of_left_le (min_le_right _ _))
  have hka := (le_div_iff₀ (by positivity : 0 < 2*((k:ℝ)+1))).mp ha₄
  obtain ⟨F,W,R,δ,h,hε⟩ := Plan.partition N hs ha ha₂
    (show 0 < γ/4 by positivity) (by
      intro x hx
      obtain ⟨U,hU,hc,ht,y,hy,hxy⟩ := harma x hx
      exact ⟨U,hU,hc,ht,y,hy,ha₂.trans_le hxy⟩)
  let ε := min (a/4) (γ/(16*((Fintype.card F:ℝ)+1)))
  have he : 0 < ε := by unfold ε; positivity
  have he₁ : ε ≤ a/4 := min_le_left _ _
  have he₂ : ε ≤ γ/(16*((Fintype.card F:ℝ)+1)) := min_le_right _ _
  have he₃ := (le_div_iff₀ (by positivity : 0 < 16*((Fintype.card F:ℝ)+1))).mp he₂
  obtain ⟨Γ,ι,d,σ,t,hn,hw,hne,hpt⟩ := hl.crossings h ha₁ he
  obtain ⟨s,hb,hres⟩ := hw.parity hn
  let C := D.tiles h
  have hc : (C.chart he.le).Covers D.Q S univ := by
    intro y hy
    obtain ⟨v,z,hz,heq⟩ := D.tiles_cover h ha₁ y hy
    exact ⟨v,mem_univ _,z,⟨z,hz,by simp [he.le]⟩,heq⟩
  have hD (v : F) : (C.chart he.le).D v ≤ 2*a := by
    change dist (W v).p (W v).q + 4*ε ≤ 2*a
    linarith [h.size v]
  have hcost := hg F (C.Port ε) H (C.net ε) (C.chart he.le) D.Q k hk
    (2*a) (by positivity) (by linarith) (by linarith) hD S univ hc harm hp s
    (subset_univ _) hb (hres.trans_ne hne) (fun z hz => hpt z (hz.trans hres))
  rw [Tiles.padded_total] at hcost
  change L+γ ≤ (∑ i, dist (W i).p (W i).q) + _ at hcost
  refine ⟨F,W,R,a,δ,ha,ha₃,h,?_⟩
  rw [Plan.totalCost,sum_sub_distrib]
  linarith

end Deck

namespace Mesh
variable {D : Deck Λ T H} {P : Λ → Prop} {Γ : ℕ → AddSubgroup B} {d : J → B}
  (M : Mesh D Γ d) (K : J → ℝ) (h : ℝ)
  [∀ n, Fintype (B ⧸ Γ n)] [Fintype J] [∀ n, DecidableEq (B ⧸ Γ n)] [DecidableEq J]
  [CompactSpace T] {a m L ρ : ℝ} {k : ℕ}

theorem buffer_rate (hi : Analytic (graphs Γ d K h) M.z a)
    (hk : Fintype.card H ≤ 2^k) (hm : ∀ t, P t → L ≤ ‖(t:A)‖)
    (hΛ : Λ ≤ Δ) (hs : ∀ w ∈ Δ, w ≠ 0 → m ≤ ‖w‖)
    (hρ : 0 < ρ) (hd : ρ ≤ D.m/8) (hL : L+65*ρ < 2*m) :
    ∃ η > 0, ∀ᶠ n in atTop, (graphs Γ d K h n).prob
      (M.Event P (fun S => ¬ Buffered D.Q Δ P L ρ (4*ρ) (S : Set T)) n) ≤ scale (L+η) n := by
  let U := fun S : NonemptyCompacts T => ¬ Buffered D.Q Δ P L ρ (4*ρ) (S : Set T)
  have hr : 0 < D.m/4/2 := by linarith [D.pos]
  have hl (S : NonemptyCompacts T) (hA : Approached (M.Fine P U) S) :
      ∃ c > L, LocalRate (graphs Γ d K h) M.z (S : Set T) (D.m/4/2) c := by
    by_cases hn : Nonempty (Nets (S : Set T))
    · obtain ⟨n,ω,R,hR,hRS⟩ := (hA ρ hρ).exists
      have ht : ¬ Buffered D.Q Δ P L ρ (3*ρ) (S : Set T) := by
        rintro ⟨t,ht,he,W,hW,hc⟩
        apply hR.2.2
        refine ⟨t,ht,he,W,hW,?_⟩
        intro p hp
        obtain ⟨q,hq,hpq⟩ := near_point hRS hp
        obtain ⟨z,hz,hqz⟩ := hc q hq
        exact ⟨z,hz,by linarith [dist_triangle p q (D.Q.π z)]⟩
      have har := M.limit_arm hA
      have har' : HasArm (S : Set T) ρ := by
        intro x hx
        obtain ⟨V,hv,hc,hx',y,hy,hxy⟩ := har x hx
        exact ⟨V,hv,hc,hx',y,hy,by linarith⟩
      obtain ⟨η,hη,hg⟩ := Deck.buffer_plan (B:=B) (J:=J) (D:=D)
        hr hρ hi.radius hk hm hΛ hs hL
      exact ⟨L+η,by linarith,local_bound _ _ (hi.plans (M.tiny K _) _ _)
        (hg _ (M.from_fine hA) hn.some S.isCompact har har' ht)⟩
    exact ⟨L+1,by linarith,packing_bound _ _ hr hi.radius (hi.pack (M.tiny K _) _) hn _⟩
  obtain ⟨c,hc,he⟩ := M.global K h hi hl
  exact ⟨c-L,by linarith,by rwa [add_sub_cancel]⟩

end Mesh
end IsingCost
#print axioms IsingCost.Deck.buffer_plan
#print axioms IsingCost.Mesh.buffer_rate
