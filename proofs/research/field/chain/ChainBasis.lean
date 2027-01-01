import CubicTorus
import Mathlib.GroupTheory.IndexNSmul
import Mathlib.LinearAlgebra.FreeModule.PID

/-!
A full rank-three lattice admits a sequence of three nontrivial
binary characters on successive kernels. The third kernel is exactly
the doubled lattice. The construction includes skew integer lattices.
-/
open IsingWind IsingWind.Flat IsingCover.Periodic
open scoped Classical
noncomputable section
namespace PeriodChain

variable {Δ : AddSubgroup Cubic}

def coords (Δ : AddSubgroup Cubic) [Δ.FiniteIndex] : Δ ≃+ Cubic := by
  have h : Module.finrank ℤ Δ.toIntSubmodule = 3 := by
    change Module.finrank ℤ Δ = 3
    rw [AddSubgroup.finrank_eq_of_finiteIndex Δ,Module.finrank_pi,Fintype.card_fin]
  exact (Module.finBasisOfFinrankEq ℤ Δ.toIntSubmodule h).equivFun.toAddEquiv

variable (e : Δ ≃+ Cubic)

def atVec (x : Cubic) := if h : x ∈ Δ then e ⟨x,h⟩ else 0
def parity (x : Cubic) (i : Fin 3) := decide (atVec e x i % 2 = 1)

theorem atVec_eq {x : Cubic} (hx : x ∈ Δ) : atVec e x = e ⟨x,hx⟩ := by
  simp [atVec,hx]

theorem parity_sub {x y : Cubic} (hx : x ∈ Δ) (hy : y ∈ Δ) (i : Fin 3) :
    parity e (x-y) i = xor (parity e x i) (parity e y i) := by
  unfold parity
  rw [atVec_eq e (Δ.sub_mem hx hy),atVec_eq e hx,atVec_eq e hy]
  change decide (e ((⟨x,hx⟩ : Δ) - ⟨y,hy⟩) i % 2 = 1) = _
  rw [map_sub, Pi.sub_apply]
  generalize e ⟨x,hx⟩ i = a
  generalize e ⟨y,hy⟩ i = b
  by_cases ha : a % 2 = 1 <;> by_cases hb : b % 2 = 1 <;> simp [ha,hb] <;> omega

def layer (k : ℕ) : AddSubgroup Cubic where
  carrier := {x | x ∈ Δ ∧ ∀ i : Fin 3, (i:ℕ) < k → parity e x i = false}
  zero_mem' := by
    refine ⟨Δ.zero_mem,fun i _ => ?_⟩
    have hv : atVec e 0 = 0 := by rw [atVec_eq e Δ.zero_mem]; exact e.map_zero
    simp [parity,hv]
  add_mem' := by
    rintro x y ⟨hx,hu⟩ ⟨hy,hv⟩
    refine ⟨Δ.add_mem hx hy,fun i hi => ?_⟩
    have hz := parity_sub e (Δ.add_mem hx hy) hy i
    rw [add_sub_cancel_right,hu i hi,hv i hi] at hz
    simpa using hz.symm
  neg_mem' := by
    rintro x ⟨hx,hu⟩
    refine ⟨Δ.neg_mem hx,fun i hi => ?_⟩
    have hz := parity_sub e Δ.zero_mem hx i
    have hv : atVec e 0 = 0 := by rw [atVec_eq e Δ.zero_mem]; exact e.map_zero
    rw [zero_sub,hu i hi] at hz
    simpa [parity,hv] using hz

theorem layer_zero : layer e 0 = Δ := by
  ext x
  exact ⟨And.left,fun hx => ⟨hx,fun _ hi => False.elim (Nat.not_lt_zero _ hi)⟩⟩

theorem layer_end : layer e 3 = Δ.map (times Cubic 2) := by
  ext x
  constructor
  · rintro ⟨hx,hp⟩
    let y : Cubic := fun i => atVec e x i / 2
    have he : (2:ℕ) • y = e ⟨x,hx⟩ := by
      rw [← atVec_eq]
      ext i
      have hn := hp i i.isLt
      simp [parity] at hn
      simp only [y, Pi.smul_apply,nsmul_eq_mul, Nat.cast_ofNat]
      omega
    let z := e.symm y
    have hz : (2:ℕ) • z = (⟨x,hx⟩:Δ) := by
      apply e.injective
      rw [map_nsmul,show e z = y from e.apply_symm_apply _,he]
    exact AddSubgroup.mem_map.mpr ⟨z,z.2, congrArg Subtype.val hz⟩
  · intro hx
    obtain ⟨y,hy,rfl⟩ := AddSubgroup.mem_map.mp hx
    change (2:ℕ) • y ∈ layer e 3
    refine ⟨Δ.nsmul_mem hy _,fun i _ => ?_⟩
    unfold parity
    rw [atVec_eq e (Δ.nsmul_mem hy _)]
    change decide (e ((2:ℕ) • (⟨y,hy⟩:Δ)) i % 2 = 1) = false
    rw [map_nsmul, Pi.smul_apply, nsmul_eq_mul]
    simp

end PeriodChain
#print axioms PeriodChain.coords
#print axioms PeriodChain.parity_sub
#print axioms PeriodChain.layer_zero
#print axioms PeriodChain.layer_end
