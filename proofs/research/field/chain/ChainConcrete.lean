import MassEstimator
import ChainFace
import ChainPhysical

open IsingWind IsingWind.Flat IsingTower BulkBridge Filter PeriodChain
open scoped Classical Topology
noncomputable section
namespace ShapeSymmetry

def D₃ : AddSubgroup Cubic where
  carrier := {x | (x 0 + x 1 + x 2) % 2 = 0}
  zero_mem' := by simp
  add_mem' := by
    intro a b ha hb
    simp only [Set.mem_ofPred_eq,Pi.add_apply] at *
    omega
  neg_mem' := by
    intro a ha
    simp only [Set.mem_ofPred_eq,Pi.neg_apply] at *
    omega

instance : D₃.FiniteIndex := by
  have h : (family (⊤ : AddSubgroup Cubic) 2).FiniteIndex := by
    constructor
    rw [volume]
    exact mul_ne_zero AddSubgroup.FiniteIndex.index_ne_zero (pow_ne_zero _ (size_pos _).ne')
  apply AddSubgroup.finiteIndex_of_le (H:=family (⊤ : AddSubgroup Cubic) 2)
  intro x hx
  obtain ⟨y,_,rfl⟩ := mem_family.mp hx
  change ((2 • y) 0 + (2 • y) 1 + (2 • y) 2) % 2 = 0
  simp only [Pi.smul_apply,nsmul_eq_mul,Nat.cast_ofNat]
  omega

def face : Cubic := ![1,1,0]
theorem triple (x : Cubic) : (![x 0,x 1,x 2] : Cubic) = x := by
  ext i; fin_cases i <;> rfl

theorem some_component {x : Cubic} (hx : x ≠ 0) : x 0 ≠ 0 ∨ x 1 ≠ 0 ∨ x 2 ≠ 0 := by
  by_contra! h
  apply hx
  ext i
  fin_cases i <;> simp [h]

variable {p u z : ℝ} (hr : Spin.Regime p u z)
theorem cube_min (x : Cubic) (hx : x ≠ 0) :
    (physical hr).ξ e₁ ≤ (physical hr).ξ x := by
  have ht (a b c : ℤ) (ha : a ≠ 0) : ρ hr 1 0 0 ≤ ρ hr a b c :=
    (le_mul_of_one_le_left (axis_pos hr).le
      (by exact_mod_cast (show 1 ≤ a.natAbs by omega) : 1 ≤ (a.natAbs:ℝ))).trans
      (axis_bound hr a b c)
  rw [← triple x]
  change ρ hr 1 0 0 ≤ ρ hr (x 0) (x 1) (x 2)
  rcases some_component hx with h|h|h
  · exact ht _ _ _ h
  · rw [xy hr (x 1) (x 0)]; exact ht _ _ _ h
  rw [xz hr (x 2) (x 1) (x 0)]; exact ht _ _ _ h

theorem face_min (x : Cubic) (hm : x ∈ D₃) (hx : x ≠ 0) :
    (physical hr).ξ face ≤ (physical hr).ξ x := by
  rw [← triple x]
  exact even_bound hr (x 0) (x 1) (x 2) hm (some_component hx)

variable {k h P : ℝ} (hp : Spin.Regime p (Spin.bond k) (Spin.activity k h))
include hp

theorem two_rates [∀ n, Fintype (Cubic ⧸ family (⊤ : AddSubgroup Cubic) n)]
    [∀ n, DecidableEq (Cubic ⧸ family (⊤ : AddSubgroup Cubic) n)]
    [∀ n, Fintype (Cubic ⧸ family D₃ n)] [∀ n, DecidableEq (Cubic ⧸ family D₃ n)]
    (hh : 0 ≤ h) :
    ∃ P : ℝ,
      Rate (fun n => pressure (family (⊤ : AddSubgroup Cubic) n) TilePressure.axis (fun _ => k) h - P)
        (Spin.spinMass k h) ∧
      Rate (fun n => pressure (family D₃ n) TilePressure.axis (fun _ => k) h - P)
        ((physical hp).ξ face) := by
  obtain ⟨P,hP⟩ := TilePressure.bulk_pressure k h
  have hs : localLaw hp TilePressure.axis (fun _ => k) h := by
    intro Γ _ _ _ c
    exact HardPin.local_spin hp Γ hh c
  have h₁ := pressure_rate hp ⊤ hs (hP ⊤) e₁ (by trivial)
    (by intro he; simpa [e₁] using congrFun he 0) (fun x _ => cube_min hp x)
  have h₂ := pressure_rate hp D₃ hs (hP D₃) face (by
    change ((1:ℤ)+1+0) % 2 = 0
    decide) (by intro he; simpa [face] using congrFun he 0) (face_min hp)
  change Rate _ ((physical hp).ξ e₁) at h₁
  rw [on_axis hp] at h₁
  exact ⟨P,h₁,h₂⟩

end ShapeSymmetry
#print axioms ShapeSymmetry.cube_min
#print axioms ShapeSymmetry.face_min
#print axioms ShapeSymmetry.two_rates
