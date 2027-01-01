import OpeningWindow
import GlueLattice

/-! Actual cubic torus and arbitrary recuts of its seam. -/
noncomputable section
namespace Opening
open FieldGlue.Box Finset IsingCover FieldParity
open scoped Classical
variable {t r s : ℕ} [NeZero t] [NeZero r] [NeZero s]
  {w : Plane r s} {κ h : ℝ}

def height (p : Pt t r s) : ℤ := p.1.val

theorem physical_levels :
    Levels (lattice t w κ h) height t (cut t r s) := by
  refine ⟨fun x => ⟨by simp [height],by unfold height; exact_mod_cast x.1.isLt⟩,?_⟩
  rintro ⟨p,i⟩
  fin_cases i
  · right
    change ((p.1+1).val:ℤ) + (t:ℤ) * bit (decide ((0:Fin 3)=0 ∧ p.1+1=0)) =
      p.1.val + 1
    have he := plus_one p.1
    have hz : (0:Fin t).val = 0 := rfl
    by_cases h : p.1.val + 1 < t
    · rw [Nat.mod_eq_of_lt h] at he
      simp [bit,show p.1+1 ≠ 0 by omega,he]
    · have ht : p.1.val + 1 = t := by omega
      rw [ht,Nat.mod_self] at he
      simp [bit,show p.1+1 = 0 by omega]
      omega
  · left
    simp [height,lattice,advance,cut,bit]
  · left
    simp [height,lattice,advance,cut,bit]

variable {V E : Type*} {G : Graph V E} {z : V → ℤ} {f : Mask E} {n k : ℤ}

def rotated (z : V → ℤ) (n k : ℤ) (x : V) :=
  z x - (k+1) + n*bit (lowSide z k x)

theorem Levels.rotated (hz : Levels G z n f) (hk : 0 ≤ k) (hn : k < n) :
    Levels G (Opening.rotated z n k) n (Opening.recut G z k f) := by
  constructor
  · intro x
    have hu := hz.1 x
    by_cases h : z x ≤ k <;> simp [Opening.rotated,lowSide,bit,h] <;> omega
  · intro e
    have h := congrArg (fun j => n*j) ((hz.recut hk hn).1 e)
    simp only [mul_add] at h
    unfold Opening.rotated
    have hh := hz.2 e
    omega

theorem physical_recut (j : Fin t) :
    Levels (lattice t w κ h) (rotated height t j.val) t
      (recut (lattice t w κ h) height j.val (cut t r s)) :=
  physical_levels.rotated (k := j.val) (by omega) (by omega)

end Opening
#print axioms Opening.physical_levels
#print axioms Opening.Levels.rotated
#print axioms Opening.physical_recut
