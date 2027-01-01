import PinSteps

open IsingCover IsingCover.Periodic Finset IsingWind IsingWind.Flat BulkBridge
open scoped Classical
noncomputable section
namespace HardPin

variable {A : Type*} [NormedAddCommGroup A] {ι : Cubic →+ A}
  {Γ : AddSubgroup Cubic} {δ m k p h : ℝ}

theorem chart (hf : Faithful Γ ι m) :
    ∃ r : Cubic ⧸ Γ → Spin.Site, Function.Injective r ∧
      ∀ w : Cubic, ‖ι w‖ < m/4 → r (proj Γ w) = atSite w := by
  have reps (i : Cubic ⧸ Γ) : ∃ w, proj Γ w = i ∧
      ((∃ x, proj Γ x = i ∧ ‖ι x‖ < m/4) → ‖ι w‖ < m/4) := by
    by_cases h : ∃ x, proj Γ x = i ∧ ‖ι x‖ < m/4
    · obtain ⟨x,hx,he⟩ := h
      exact ⟨x,hx,fun _ => he⟩
    · exact ⟨rep Γ i,proj_rep _ _,fun g => False.elim (h g)⟩
  choose r hr he using reps
  have hin : Function.Injective r := Function.LeftInverse.injective (g:=proj Γ) hr
  refine ⟨atSite ∘ r, site_injective.comp hin, ?_⟩
  intro w hw
  apply congrArg atSite
  by_contra hh
  have hu := hf _ ((proj_eq Γ).mp (hr (proj Γ w))) (sub_ne_zero.mpr hh)
  rw [map_sub] at hu
  have hv := he (proj Γ w) ⟨w,rfl,hw⟩
  linarith [norm_sub_le (ι (r (proj Γ w))) (ι w),norm_nonneg (ι w)]

theorem advance (hl : ∀ j, ‖ι (basis j)‖ ≤ δ) {w : Cubic} {n : ℕ}
    (hw : ‖ι w‖ + ((n+1:ℕ):ℝ)*δ < m/4) (j : Dir) :
    ‖ι (shift w j)‖ + (n:ℝ)*δ < m/4 := by
  have hstep : ‖ι (move j)‖ ≤ δ := by
    cases j with
    | inl d => exact hl d
    | inr d => simpa only [move,Sum.elim_inr,map_neg,_root_.norm_neg] using hl d
  rw [Nat.cast_add,Nat.cast_one] at hw
  rw [shift,map_add]
  linarith [norm_add_le (ι w) (ι (move j))]

variable [Fintype (Cubic ⧸ Γ)] [DecidableEq (Cubic ⧸ Γ)]

theorem chart_compare (hf : Faithful Γ ι m) (hm : 0 < m) (hl : ∀ j, ‖ι (basis j)‖ ≤ δ)
    (hd : δ < m) (hp : Spin.Regime p (Spin.bond k) (Spin.activity k h))
    (q : ℕ) (hq : q*δ ≤ m/8) (w : Cubic) (hw : ‖ι w‖ < m/8) :
    |(lattice Γ basis (fun _ => k) h).covariance 0 (proj Γ w) / 2 -
      (physical hp).bulk.F w| ≤ 16*(1/2:ℝ)^q := by
  obtain ⟨r,hin,hr⟩ := chart hf
  have nz (j : Fin 3) : proj Γ (basis j) ≠ 0 := by
    intro hj
    have he : proj Γ (basis j) = proj Γ 0 := by rwa [map_zero]
    have hmem := (proj_eq Γ).mp he
    rw [sub_zero] at hmem
    linarith [hf _ hmem (basis_ne j),hl j]
  let C := periodic Γ basis (fun _ => (0:ℝ)) nz (Fintype.card_fin _) hp
    (δ:=0) (by simp)
  let I := fun (n : ℕ) (i : Cubic ⧸ Γ) =>
    ∃ x : Cubic, proj Γ x = i ∧ ‖ι x‖ + (n:ℝ)*δ < m/4
  have hi : I q 0 := ⟨0,map_zero _,by rw [map_zero,norm_zero]; linarith⟩
  have hj : I q (proj Γ w) := ⟨w,rfl,by linarith⟩
  have hn : 0 ≤ δ := (norm_nonneg _).trans (hl 0)
  have step (n : ℕ) (i : Cubic ⧸ Γ) (ht : I (n+1) i) (j : Dir) : I n (C.neigh i j) := by
    obtain ⟨x,rfl,hx⟩ := ht
    exact ⟨shift x j,(neighbors Γ x j).symm,advance hl hx j⟩
  have heat_ok (n : ℕ) (i : Cubic ⧸ Γ) (ht : I (n+1) i) (B : Finset Spin.Site) :
      C.prob i (readGas r B) =
        Spin.heat Spin.cubic (Spin.bond k) (Spin.activity k h) (r i) B := by
    obtain ⟨x,rfl,hx⟩ := ht
    have hx' : ‖ι x‖ < m/4 := by linarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) (n+1)) hn]
    have hnb (j : Dir) : r (proj Γ (shift x j)) = atSite (shift x j) := by
      apply hr
      linarith [advance hl hx j,mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) hn]
    change heat _ _ (degree (adj (proj Γ ∘ basis) (proj Γ x)) (readGas r B)) = _
    rw [count_heat Γ x hnb,hr x hx']
    rfl
  have hfin := C.bulk_bound hp.interaction.le hp.occupied hin step heat_ok q hi hj
  have hz := hr 0 (by rw [map_zero,norm_zero];linarith)
  rw [map_zero,map_zero] at hz
  rw [hz,hr w (by linarith)] at hfin
  exact hfin

end HardPin
#print axioms HardPin.chart
#print axioms HardPin.chart_compare
