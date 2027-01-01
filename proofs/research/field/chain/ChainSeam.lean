import ChainTiling
open IsingCover IsingCover.Periodic IsingWind.Flat IsingWind Finset Real
open scoped Classical
noncomputable section
namespace TilePressure

theorem log_sum_le {I : Type} [Fintype I] [Nonempty I] (f g : I → ℝ) (D : ℝ)
    (h : ∀ i, f i - g i ≤ D) :
    log (∑ i, exp (f i)) - log (∑ i, exp (g i)) ≤ D := by
  have hf : 0 < ∑ i, exp (f i) := sum_pos (fun i _ => exp_pos _) univ_nonempty
  have hg : 0 < ∑ i, exp (g i) := sum_pos (fun i _ => exp_pos _) univ_nonempty
  rw [sub_le_iff_le_add,log_le_iff_le_exp hf,exp_add,exp_log hg,Finset.mul_sum]
  apply sum_le_sum
  intro i _
  rw [← exp_add,exp_le_exp]
  exact sub_le_iff_le_add.mp (h i)

variable {V B : Type} [AddCommGroup V] {n : ℕ} [NeZero n]
  [Fintype V] [Fintype B] [DecidableEq V] [DecidableEq B] (k h : ℝ)

omit [AddCommGroup V] in
theorem factor (e : B × Grid n ≃ V) :
    (∑ s : Spin V, exp (∑ b, energy k h (jump n) (readTile e s b))) =
      (model (jump n) k h).Z ^ Fintype.card B := by
  let f (a : B → Spin (Grid n)) := ∏ b, exp (energy k h (jump n) (a b))
  have hs : (∑ s : Spin V, exp (∑ b, energy k h (jump n) (readTile e s b))) =
      ∑ a, f a :=
    Fintype.sum_equiv (readTile e) _ _ (fun s => exp_sum _ _)
  rw [hs]
  unfold f
  rw [← Fintype.prod_sum (κ:=fun _ : B => Spin (Grid n))
    (fun _ a => exp (energy k h (jump n) a))]
  simp only [prod_const,card_univ,Graph.Z,weight]

theorem gap (e : B × Grid n ≃ V) (d : Fin 3 → V)
    (ht : ∀ b a j, a j ≠ -1 → e (b,a+jump n j) = e (b,a) + d j) :
    |(model d k h).pressure - (model (jump n) k h).pressure| ≤ 6*|k|/(n:ℝ) := by
  let D := Fintype.card V * (6*|k|/(n:ℝ))
  let f := energy k h d
  let g := fun s => ∑ b, energy k h (jump n) (readTile e s b)
  have h1 (s) : |f s - g s| ≤ D := total_bound k h e d ht s
  have h2 : |log (∑ s, exp (f s)) - log (∑ s, exp (g s))| ≤ D := by
    rw [abs_sub_le_iff]
    exact ⟨log_sum_le f g D (fun s => (abs_sub_le_iff.mp (h1 s)).1),
      log_sum_le g f D (fun s => (abs_sub_le_iff.mp (h1 s)).2)⟩
  have hz : ∑ s, exp (f s) = (model d k h).Z := by simp only [Graph.Z,weight,f]
  unfold g at h2
  rw [hz,factor,log_pow] at h2
  have hv : (Fintype.card V:ℝ) = Fintype.card B * (Fintype.card (Grid n):ℝ) := by
    rw [← Nat.cast_mul,← Fintype.card_prod,Fintype.card_congr e]
  unfold Graph.pressure
  have hV : 0 < (Fintype.card V:ℝ) := by positivity
  apply (mul_le_mul_iff_right₀ hV).mp
  have hh (x y : ℝ) : (Fintype.card V:ℝ) *
      |x / (Fintype.card V:ℝ) - y / (Fintype.card (Grid n):ℝ)| =
      |x - (Fintype.card B:ℝ)*y| := by
    conv_lhs => lhs; rw [← abs_of_pos hV]
    rw [← abs_mul,mul_sub,mul_div_cancel₀ _ hV.ne']
    rw [hv]
    congr 2
    field_simp
  rw [hh]
  exact h2

theorem seam_bound {Γ : AddSubgroup Cubic} [Fintype (Cubic ⧸ Γ)] [DecidableEq (Cubic ⧸ Γ)]
    (hq : Γ ≤ (reduce n).ker) :
    |pressure Γ axis (fun _ => k) h - (model (jump n) k h).pressure| ≤ 6*|k|/(n:ℝ) := by
  let : Fintype (down hq).ker := Fintype.ofFinite _
  exact gap k h (tiles hq) (proj Γ ∘ axis) (tile_neighbor hq)

end TilePressure
#print axioms TilePressure.log_sum_le
#print axioms TilePressure.factor
#print axioms TilePressure.gap
#print axioms TilePressure.seam_bound
