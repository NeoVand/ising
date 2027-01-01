import WindCubic
import SpinTrace

open IsingCover IsingCover.Periodic IsingWind.Flat IsingBand Finset
noncomputable section
namespace TransferBridge

abbrev Box (m n : ℕ) := Fin m × Mom n
variable {m n : ℕ} [NeZero m] [NeZero n]

def modFin (m : ℕ) [NeZero m] : ℤ →+ Fin m := by
  cases m with
  | zero => exact False.elim (NeZero.ne 0 rfl)
  | succ m => exact Int.castAddHom (ZMod (m+1))

theorem mod_onto (x : Fin m) : ∃ y, modFin m y = x := by
  cases m with
  | zero => exact False.elim (NeZero.ne 0 rfl)
  | succ m =>
    change ∃ y : ℤ, (y : ZMod (m+1)) = (show ZMod (m+1) from x)
    exact ZMod.intCast_surjective _

theorem mod_zero (x : ℤ) : modFin m x = 0 ↔ (m:ℤ) ∣ x := by
  cases m with
  | zero => exact False.elim (NeZero.ne 0 rfl)
  | succ m => exact ZMod.intCast_zmod_eq_zero_iff_dvd x (m+1)

theorem mod_one (m : ℕ) [NeZero m] : modFin m 1 = 1 := by
  cases m with
  | zero => exact False.elim (NeZero.ne 0 rfl)
  | succ m => exact Int.cast_one (R:=ZMod (m+1))

def grid (m n : ℕ) [NeZero m] [NeZero n] : Cubic →+ Box m n where
  toFun w := (modFin m (w 0),modFin n (w 1),modFin n (w 2))
  map_zero' := by simp
  map_add' := by intro x y; simp

theorem grid_onto : Function.Surjective (grid m n) := by
  rintro ⟨a,b,c⟩
  obtain ⟨x,hx⟩ := mod_onto a
  obtain ⟨y,hy⟩ := mod_onto b
  obtain ⟨z,hz⟩ := mod_onto c
  exact ⟨![x,y,z], Prod.ext hx (Prod.ext hy hz)⟩

def BoxPeriod (Γ : AddSubgroup Cubic) (m n : ℕ) : Prop :=
  ∀ w : Cubic, w ∈ Γ ↔ (m:ℤ) ∣ w 0 ∧ (n:ℤ) ∣ w 1 ∧ (n:ℤ) ∣ w 2

variable {Γ : AddSubgroup Cubic}

theorem ker_grid (hg : BoxPeriod Γ m n) : Γ = (grid m n).ker := by
  ext w
  rw [hg,AddMonoidHom.mem_ker]
  simp [grid,mod_zero]

def axis (j : Fin 3) : Cubic := fun i => if i = j then 1 else 0

def moves (m n : ℕ) [NeZero m] [NeZero n] : Fin 3 → Box m n :=
  ![(1,0,0),(0,1,0),(0,0,1)]

theorem coords (hg : BoxPeriod Γ m n) :
    ∃ e : (Cubic ⧸ Γ) ≃+ Box m n, ∀ j, e (proj Γ (axis j)) = moves m n j := by
  rw [ker_grid hg]
  refine ⟨QuotientAddGroup.quotientKerEquivOfSurjective _ grid_onto,?_⟩
  intro j
  change grid m n (axis j) = _
  fin_cases j <;> simp [grid,axis,moves,mod_one]

end TransferBridge
#print axioms TransferBridge.coords
