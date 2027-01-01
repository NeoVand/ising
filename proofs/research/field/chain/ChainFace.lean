import ChainSymmetry
/-! Concrete minimizing periods for the cubic lattice and its even-sum sublattice. -/
open IsingWind.Flat BulkBridge Spin
noncomputable section
namespace ShapeSymmetry
variable {p u z : ℝ} (hr : Regime p u z)

theorem yz (a b c : ℤ) : ρ hr a c b = ρ hr a b c := by
  rw [← xy hr a c, ← xz hr c a b, ← xy hr b a]

theorem abs_x (a b c : ℤ) : ρ hr |a| b c = ρ hr a b c := by
  rcases le_total 0 a with ha|ha
  · rw [abs_of_nonneg ha]
  rw [abs_of_nonpos ha,← xz hr (-a) b c,mirror,xz]

theorem abs_y (a b c : ℤ) : ρ hr a |b| c = ρ hr a b c := by
  rw [xy,abs_x,xy]

theorem axis_bound (a b c : ℤ) :
    (a.natAbs:ℝ) * ρ hr 1 0 0 ≤ ρ hr a b c := by
  have he : a.natAbs • e₁ = (![|a|,0,0] : Cubic) := by
    ext i; fin_cases i <;> simp [e₁]
  have hv := BulkBridge.norm_mul hr e₁ a.natAbs
  rw [he] at hv
  change ρ hr |a| 0 0 = _ at hv
  rw [abs_x] at hv
  change (a.natAbs:ℝ) * (physical hr).ξ e₁ ≤ _
  rw [← hv]
  apply le_trans _ (erase hr a b c)
  rw [← yz hr a b 0]
  exact erase hr a _ b

theorem diagonal_up : ρ hr 1 1 0 ≤ 2 * ρ hr 1 0 0 := by
  have he : (![1,0,0] : Cubic) + ![0,1,0] = ![1,1,0] := by ext i; fin_cases i <;> simp
  have h := norm_add hr ![1,0,0] ![0,1,0]
  rw [he] at h
  change ρ hr 1 1 0 ≤ ρ hr 1 0 0 + ρ hr 0 1 0 at h
  rw [xy hr 1 0] at h
  linarith

theorem diagonal_low : ρ hr 1 0 0 ≤ ρ hr 1 1 0 := by
  simpa using axis_bound hr 1 1 0

theorem axis_pos : 0 < ρ hr 1 0 0 := by
  unfold ρ
  rw [← point_norm,norm_pos_iff]
  intro he
  have hn := point_inj hr (he.trans (point hr).map_zero.symm)
  simpa using congrFun hn 0

theorem wide {a : ℤ} (b c : ℤ) (ha : 2 ≤ a.natAbs) : ρ hr 1 1 0 ≤ ρ hr a b c :=
  (diagonal_up hr).trans ((mul_le_mul_of_nonneg_right (by exact_mod_cast ha) (axis_pos hr).le).trans
    (axis_bound hr a b c))

theorem both {a b : ℤ} (c : ℤ) (ha : a ≠ 0) (hb : b ≠ 0) : ρ hr 1 1 0 ≤ ρ hr a b c := by
  by_cases h : 2 ≤ a.natAbs
  · exact wide hr b c h
  by_cases h' : 2 ≤ b.natAbs
  · rw [xy hr b a c]; exact wide hr a c h'
  have ax : |a| = 1 := by rw [← Int.natCast_natAbs]; omega
  have bx : |b| = 1 := by rw [← Int.natCast_natAbs]; omega
  have he := erase hr a b c
  rw [← abs_x hr a b 0,← abs_y hr |a| b 0,ax,bx] at he
  exact he

theorem even_bound (a b c : ℤ) (hp : (a+b+c) % 2 = 0)
    (hn : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) : ρ hr 1 1 0 ≤ ρ hr a b c := by
  by_cases ha : a = 0
  · subst a
    by_cases hb : b = 0
    · subst b
      rw [← xz hr 0 0 c]
      exact wide hr 0 0 (by omega)
    by_cases hc : c = 0
    · subst c
      rw [← xy hr 0 b]
      exact wide hr 0 0 (by omega)
    rw [← xz hr 0 b c]
    exact both hr 0 hc hb
  by_cases hb : b = 0
  · subst b
    by_cases hc : c = 0
    · subst c; exact wide hr 0 0 (by omega)
    rw [← yz hr a 0 c]
    exact both hr 0 ha hc
  exact both hr c ha hb

end ShapeSymmetry
#print axioms ShapeSymmetry.axis_bound
#print axioms ShapeSymmetry.diagonal_up
#print axioms ShapeSymmetry.diagonal_low
#print axioms ShapeSymmetry.even_bound
