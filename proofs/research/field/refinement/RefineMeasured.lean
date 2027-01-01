import RefineInterval

/-! Raw shifted partition sums determine both interval variants. The
individual finite-volume guarantees need no large-size hypotheses. -/
noncomputable section
open Real Finset Filter IsingBand FieldBand Spin MomentInterval
namespace WindingBand
variable {n : ℕ} [NeZero n] {κ h lam m b : ℝ} {S : Spectrum n}

def inBox (z : Traces n) (l lam : ℝ) (S : Spectrum n) : Prop :=
  0 < l ∧ l ≤ lam^n ∧
  (∀ q, bLow z l q ≤ S.rho q^n ∧ S.rho q^n ≤ bHigh z l q) ∧
  (let p := cylinderPressure n lam - 2*S.band n/(n:ℝ)^3
   pLow z l ≤ p ∧ p ≤ pHigh z l)

structure Refined (z : Traces n) (lam : ℝ) (S : Spectrum n) : Prop where
  sharp : inBox z (ell z) lam S
  iterated : ∀ i, inBox z (ellAt z i) lam S
  prev : floorP z ≤ sharpFloor z ∧ sharpCeil z ≤ ceilingP z
  stronger : ∀ i, pLow z (ellAt z i) ≤ sharpFloor z ∧ sharpCeil z ≤ pHigh z (ellAt z i)

variable (H : Data κ h (physicalGrid n) lam S)

include H in
theorem Data.refined_aux {l : ℝ} (hl : 0 < l) (hx : l ≤ lam^n) :
    inBox (MomentInterval.Z S lam) l lam S := by
  have hn : 0 < (n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  refine ⟨hl,hx,refined_sector S H.pos H.le_one hl hx,?_⟩
  have he : cylinderPressure n lam - 2*S.band n/(n:ℝ)^3 =
      (log (lam^n) - 2*S.band n)/(n:ℝ)^3 := by
    rw [cylinderPressure,log_pow]
    field_simp
  dsimp only
  rw [he]
  exact refined_interval S H.pos H.le_one hl hx

include H in
theorem Data.refined : Refined (measured (n:=n) κ h) lam S := by
  rw [H.measured_eq]
  obtain ⟨h₀,h₁,h₂,_,hi⟩ := tightened S H.pos H.le_one
  exact ⟨H.refined_aux (h₀.trans_le h₁) h₂,
    fun i => H.refined_aux (hi i).1 ((hi i).2.trans h₂),sharp_inside S H.pos H.le_one,
    fun i => nested S H.pos H.le_one (hi i).1 (hi i).2 h₂⟩

theorem physical_refined (hn : 3 ≤ n) (hκ : 0 < κ) (h : ℝ) :
    ∃ (lam : ℝ) (S : Spectrum n), Data κ h (physicalGrid n) lam S ∧
      Refined (measured (n:=n) κ h) lam S := by
  obtain ⟨l,s,H⟩ := data_exists hn hκ h (physicalGrid n)
  exact ⟨l,s,H,H.refined⟩

theorem Conclusion.refined_bulk {A : Mom n → ℝ}
    (D : Conclusion κ h b (physicalGrid n) A lam S) :
    sharpFloor (measured (n:=n) κ h) - 8*rate b n/n ≤ FieldTower.bulk κ h ∧
    FieldTower.bulk κ h ≤ sharpCeil (measured (n:=n) κ h) + 8*rate b n/n := by
  obtain ⟨hl,hu⟩ := D.data.refined.sharp.2.2.2
  unfold sharpFloor sharpCeil
  constructor <;> linarith only [hl,hu,abs_le.mp D.estimate]

omit [NeZero n] in
theorem refined_from_deficits {L : ∀ n, Mom n → ℝ}
    (hκ : 0 < κ) (hmb : m < b) (hb : b < 2*m)
    (B : Input κ h m b physicalGrid L) :
    ∀ᶠ n : ℕ in atTop, ∀ [NeZero n],
      let z := measured (n:=n) κ h
      sharpFloor z - 8*rate b n/n ≤ FieldTower.bulk κ h ∧
      FieldTower.bulk κ h ≤ sharpCeil z + 8*rate b n/n ∧
      sharpCeil z - sharpFloor z ≤ 22*rate b n/n ∧
      |(sharpFloor z + sharpCeil z)/2 - FieldTower.bulk κ h| ≤ 19*rate b n/n := by
  obtain ⟨s,l,D⟩ := from_deficits hκ hmb hb B
  filter_upwards [D,width_from_deficits hκ hmb hb B] with n hd hw
  intro inst
  obtain ⟨h₁,h₂⟩ := Conclusion.refined_bulk hd
  obtain ⟨h₃,h₄⟩ := (Conclusion.data hd).refined.prev
  have hk := (sub_le_sub h₄ h₃).trans (@hw inst)
  refine ⟨h₁,h₂,hk,?_⟩
  rw [mul_div_assoc] at h₁ h₂ hk
  rw [mul_div_assoc,abs_le]
  constructor <;> linarith only [h₁,h₂,hk]

end WindingBand
#print axioms WindingBand.Data.refined_aux
#print axioms WindingBand.Data.refined
#print axioms WindingBand.physical_refined
#print axioms WindingBand.Conclusion.refined_bulk
#print axioms WindingBand.refined_from_deficits

