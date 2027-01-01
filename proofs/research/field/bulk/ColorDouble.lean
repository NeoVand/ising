import ColorDrop
noncomputable section
open IsingCover IsingCover.Periodic IsingWind IsingWind.Flat TilePressure
open Real Finset Filter Topology
open scoped Classical
namespace FieldColor

open PeriodChain

theorem twice (Δ : AddSubgroup Cubic) {n : ℕ} (hn : 0 < n) :
    (family Δ n).map (times Cubic 2) = family Δ (2*n) := by
  ext x
  rw [AddSubgroup.mem_map,mem_family,size_eq (by omega : 0 < 2*n)]
  simp_rw [mem_family,size_eq hn,mul_smul]
  constructor
  · rintro ⟨_,⟨v,hv,rfl⟩,rfl⟩
    exact ⟨v,hv,rfl⟩
  · rintro ⟨v,hv,rfl⟩
    exact ⟨_,⟨v,hv,rfl⟩,rfl⟩

theorem doubling (Δ : AddSubgroup Cubic) [Δ.FiniteIndex]
    [∀ m, Fintype (Cubic ⧸ family Δ m)] [∀ m, DecidableEq (Cubic ⧸ family Δ m)]
    {k : Fin 3 → ℝ} {h : ℝ} {n : ℕ} (hn : 0 < n) (hk : ∀ j, 0 ≤ k j) (hh : 0 < h) :
    0 ≤ pressure (family Δ n) axis k h - pressure (family Δ (2*n)) axis k h ∧
    pressure (family Δ n) axis k h - pressure (family Δ (2*n)) axis k h ≤
      3 * cost h n / (2*n) := by
  let : NeZero n := ⟨hn.ne'⟩
  let : (family Δ n).FiniteIndex := by
    constructor
    rw [volume]
    exact mul_ne_zero AddSubgroup.FiniteIndex.index_ne_zero (pow_ne_zero _ (size_pos _).ne')
  let e := coords (family Δ n)
  let Γ₁ := layer e 1
  let Γ₂ := layer e 2
  let : Γ₁.FiniteIndex := finite_layer e (by decide : 1 ≤ 3)
  let : Γ₂.FiniteIndex := finite_layer e (by decide : 2 ≤ 3)
  let : Fintype (Cubic ⧸ Γ₁) := AddSubgroup.fintypeQuotientOfFiniteIndex
  let : Fintype (Cubic ⧸ Γ₂) := AddSubgroup.fintypeQuotientOfFiniteIndex
  have h₀ := scaled Δ hn
  have h₁ : Γ₁ ≤ (reduce n).ker := fun _ hx => h₀ hx.1
  have h₂ : Γ₂ ≤ (reduce n).ker := fun _ hx => h₀ hx.1
  have a := step (Γ' := Γ₁) _ (kernel e 0 (layer_zero e).symm) h₀ hk hh
  have b := step (Γ := Γ₁) (Γ' := Γ₂) _ (kernel e 1 rfl) h₁ hk hh
  have c := step (Γ := Γ₂) _ ((third_kernel e rfl).trans (twice Δ hn)) h₂ hk hh
  rw [mul_div_assoc (3:ℝ)]
  constructor <;> linarith only [a.1,a.2,b.1,b.2,c.1,c.2]

end FieldColor
#print axioms FieldColor.twice
#print axioms FieldColor.doubling
