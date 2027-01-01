import ChainBasis

open IsingWind IsingWind.Flat IsingCover.Periodic BulkBridge
open scoped Classical
noncomputable section
namespace PeriodChain

variable {Δ Γ : AddSubgroup Cubic} (e : Δ ≃+ Cubic)

theorem layer_le {k l : ℕ} (h : k ≤ l) : layer e l ≤ layer e k := by
  rintro x ⟨hx,hh⟩
  exact ⟨hx,fun i hi => hh i (lt_of_lt_of_le hi h)⟩

theorem finite_layer [Δ.FiniteIndex] {k : ℕ} (hk : k ≤ 3) :
    (layer e k).FiniteIndex := by
  have h : (family Δ 2).FiniteIndex := by
    constructor
    rw [volume]
    exact mul_ne_zero AddSubgroup.FiniteIndex.index_ne_zero (pow_ne_zero _ (size_pos _).ne')
  apply AddSubgroup.finiteIndex_of_le (H:=family Δ 2)
  change Δ.map (times Cubic 2) ≤ _
  rw [← layer_end e]
  exact layer_le e hk

def bit (i : Fin 3) (hg : Γ = layer e i) : Character Γ where
  bit x := parity e x i
  sub x hx y hy := by
    rw [hg] at hx hy
    exact parity_sub e hx.1 hy.1 i
  nonzero := by
    let u : Cubic := fun j => if j = i then 1 else 0
    let v := e.symm u
    have hv : atVec e (v:Cubic) = u := by
      rw [atVec_eq e v.2]
      exact e.apply_symm_apply u
    rw [hg]
    refine ⟨v,⟨v.2,fun j hj => ?_⟩,?_⟩
    · have hne : j ≠ i := ne_of_lt (show j < i from hj)
      simp [parity,hv,u,hne]
    simp [parity,hv,u]

theorem kernel (i : Fin 3) (h : Γ = layer e i) :
    (bit e i h).kernel = layer e (i.val+1) := by
  ext x
  change (x ∈ Γ ∧ parity e x i = false) ↔ _
  rw [h]
  constructor
  · rintro ⟨⟨hx,hu⟩,hi⟩
    refine ⟨hx,fun j hj => ?_⟩
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with h'|h'
    · exact hu j h'
    rw [Fin.ext h',hi]
  rintro ⟨hx,hu⟩
  exact ⟨⟨hx,fun j hj => hu _ (Nat.lt_succ_of_lt hj)⟩,hu i (Nat.lt_succ_self _)⟩

theorem third_kernel (h : Γ = layer e 2) :
    (bit e 2 h).kernel = Δ.map (times Cubic 2) :=
  (kernel e 2 h).trans (layer_end e)

variable {p u z : ℝ} (hr : Spin.Regime p u z)

def push (c : Character Γ) : Character (periods hr Γ) where
  bit x := c.bit (Function.invFun (point hr) x)
  sub := by
    intro x hx y hy
    obtain ⟨a,ha,rfl⟩ := AddSubgroup.mem_map.mp hx
    obtain ⟨b,hb,rfl⟩ := AddSubgroup.mem_map.mp hy
    simp only [← map_sub,Function.leftInverse_invFun (point_inj hr) _,c.sub _ ha _ hb]
  nonzero := by
    obtain ⟨w,hw,hb⟩ := c.nonzero
    exact ⟨_, AddSubgroup.mem_map.mpr ⟨w,hw,rfl⟩,by
      rw [Function.leftInverse_invFun (point_inj hr)]; exact hb⟩

theorem next_push (c : Character Γ) :
    IsingWind.Flat.next (embedding hr Γ) (push hr c) = c.kernel := by
  ext x
  change (x ∈ Γ ∧ point hr x ∈ periods hr Γ ∧
    c.bit (Function.invFun (point hr) (point hr x)) = false) ↔ x ∈ Γ ∧ c.bit x = false
  rw [Function.leftInverse_invFun (point_inj hr)]
  exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,AddSubgroup.mem_map.mpr ⟨x,h.1,rfl⟩,h.2⟩⟩

end PeriodChain
#print axioms PeriodChain.finite_layer
#print axioms PeriodChain.bit
#print axioms PeriodChain.kernel
#print axioms PeriodChain.third_kernel
#print axioms PeriodChain.push
#print axioms PeriodChain.next_push
