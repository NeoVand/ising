import ChainCharacter

/-! The pressure exponent on every full lattice, with local spin input. -/
open IsingTower IsingWind IsingWind.Flat IsingCover.Periodic IsingCost BulkBridge Filter
open scoped Classical Topology
noncomputable section
namespace PeriodChain

variable {p u z : ℝ} (hr : Spin.Regime p u z)
variable {J : Type} [Fintype J] {d : J → Cubic} {K : J → ℝ} {h P : ℝ}

def localLaw (d : J → Cubic) (K : J → ℝ) (h : ℝ) :=
  ∀ (Γ : AddSubgroup Cubic) [Γ.FiniteIndex]
    [∀ n, Fintype (Cubic ⧸ family Γ n)] [∀ n, DecidableEq (Cubic ⧸ family Γ n)]
    (c : Character (periods hr Γ)),
      LocalSpin (mesh (embedding hr Γ) (cell hr Γ) c d) K h (physical hr).bulk

variable (Δ : AddSubgroup Cubic) [Δ.FiniteIndex]

/-- Existence of an actual shortest nonzero vector in the original lattice. -/
theorem shortest_period :
    ∃ w ∈ Δ, w ≠ 0 ∧ ∀ x ∈ Δ, x ≠ 0 → (physical hr).bulk.ξ w ≤ (physical hr).bulk.ξ x := by
  let X := cell hr Δ
  let c := bit (coords Δ) 0 (layer_zero _).symm
  obtain ⟨u,hu,ho⟩ := (push hr c).nonzero
  have hne : u ≠ 0 := by
    intro he
    rw [he,Character.zero] at ho
    contradiction
  let F := (finite_periods X.pos X.systole ‖u‖).toFinset
  let R := F.filter (fun l : periods hr Δ => (l:Ambient hr) ≠ 0)
  have hn : R.Nonempty := by
    exact ⟨⟨u,hu⟩,Finset.mem_filter.mpr ⟨(Set.Finite.mem_toFinset _).mpr (le_refl ‖u‖),hne⟩⟩
  obtain ⟨l,hl,hm⟩ := Finset.exists_min_image R (fun t => ‖(t:Ambient hr)‖) hn
  obtain ⟨hf,hb⟩ := Finset.mem_filter.mp hl
  obtain ⟨w,hw,he⟩ := AddSubgroup.mem_map.mp l.2
  have hw' : w ≠ 0 := by rintro rfl; rw [map_zero] at he; exact hb he.symm
  refine ⟨w,hw,hw',?_⟩
  intro x hx hx'
  change (physical hr).ξ w ≤ (physical hr).ξ x
  rw [← point_norm, ← point_norm, he]
  have hz : point hr x ≠ 0 := fun e => hx' (point_inj hr (e.trans (point hr).map_zero.symm))
  let t : periods hr Δ := ⟨point hr x, AddSubgroup.mem_map.mpr ⟨_,hx,rfl⟩⟩
  by_cases h : ‖point hr x‖ ≤ ‖u‖
  · exact hm t (Finset.mem_filter.mpr ⟨(Set.Finite.mem_toFinset _).mpr h,hz⟩)
  have hv := (Set.Finite.mem_toFinset (finite_periods X.pos X.systole ‖u‖)).mp hf
  exact le_trans (show ‖(l:Ambient hr)‖ ≤ ‖u‖ from hv) (le_of_not_ge h)

variable [∀ n, Fintype (Cubic ⧸ family Δ n)] [∀ n, DecidableEq (Cubic ⧸ family Δ n)]

theorem refine (hspin : localLaw hr d K h) (c : Character Δ) :
    ∃ v, Refinement (physical hr).bulk d K h Δ c.kernel v := by
  rw [← next_push hr c]
  exact BulkBridge.odd hr Δ (push hr c) (hspin Δ _)

theorem pressure_rate [DecidableEq J] (hspin : localLaw hr d K h)
    (hl : Tendsto (fun n => pressure (family Δ n) d K h) atTop (𝓝 P))
    (w : Cubic) (hw : w ∈ Δ) (hn : w ≠ 0)
    (hmin : ∀ x ∈ Δ, x ≠ 0 → (physical hr).bulk.ξ w ≤ (physical hr).bulk.ξ x) :
    Rate (fun n => pressure (family Δ n) d K h - P) ((physical hr).bulk.ξ w) := by
  let e := coords Δ
  let Γ₁ := layer e 1
  let Γ₂ := layer e 2
  let : Γ₁.FiniteIndex := finite_layer e (by decide : 1 ≤ 3)
  let : Γ₂.FiniteIndex := finite_layer e (by decide : 2 ≤ 3)
  let : ∀ n, Fintype (Cubic ⧸ family Γ₁ n) := vertices Γ₁
  let : ∀ n, Fintype (Cubic ⧸ family Γ₂ n) := vertices Γ₂
  obtain ⟨v₀,h₀⟩ := refine hr Δ hspin (bit e 0 (layer_zero e).symm)
  obtain ⟨v₁,h₁⟩ := refine hr Γ₁ hspin (bit e 1 rfl)
  obtain ⟨v₂,h₂⟩ := refine hr Γ₂ hspin (bit e 2 rfl)
  rw [kernel] at h₀ h₁
  rw [third_kernel] at h₂
  have hm : 0 < (physical hr).bulk.ξ w := by
    change 0 < (physical hr).ξ w
    rw [← point_norm]
    exact norm_pos_iff.mpr (fun e => hn (point_inj hr (e.trans (point hr).map_zero.symm)))
  have s₀ : Refinement (physical hr).bulk d K h Δ Γ₁ v₀ := h₀
  have s₁ : Refinement (physical hr).bulk d K h Γ₁ Γ₂ v₁ := h₁
  have s₂ : Refinement (physical hr).bulk d K h Γ₂ (Δ.map (times Cubic 2)) v₂ := h₂
  have hq := excess_rate s₀.toStage s₁.toStage s₂.doubled hl
  rwa [shortest s₀.toStage s₁.toStage s₂.doubled (dilates Δ) cubic_free hw hm hn hmin] at hq

theorem pressure_limit [DecidableEq J] (hspin : localLaw hr d K h)
    (hl : Tendsto (fun n => pressure (family Δ n) d K h) atTop (𝓝 P))
    (w : Cubic) (hw : w ∈ Δ) (hn : w ≠ 0)
    (hmin : ∀ x ∈ Δ, x ≠ 0 → (physical hr).bulk.ξ w ≤ (physical hr).bulk.ξ x) :
    Tendsto (fun n : ℕ => -Real.log (pressure (family Δ n) d K h - P) / n)
      atTop (𝓝 ((physical hr).bulk.ξ w)) := by
  exact (pressure_rate hr Δ hspin hl w hw hn hmin).limit

end PeriodChain
#print axioms PeriodChain.shortest_period
#print axioms PeriodChain.refine
#print axioms PeriodChain.pressure_rate
#print axioms PeriodChain.pressure_limit
