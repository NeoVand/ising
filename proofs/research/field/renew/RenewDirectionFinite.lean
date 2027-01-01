import ZeroPenalty

/-! The two-source expansion is supported on components of at least
distance plus one sites. Field comparison then gains two factors for
each of these sites. The support argument excludes zero-mass states. -/
noncomputable section
namespace FieldParity.Local.Zero
open Finset IsingCover Real Filter Topology IsingWind.Flat TilePressure
open scoped Classical
variable {κ h b : ℝ}
variable {V E : Type} [DecidableEq V]
variable {a d : ℝ} {x : Cubic}

theorem covariance_on_large [Fintype V] [Fintype E] (G : Graph V E)
    {u v : V} (hne : u ≠ v) {p : V → ℤ} (hp : Height G p)
    {l : ℕ} (hl : p v + l ≤ p u) :
    G.covariance u v =
      ConeMass.Chart.mass G {u,v} (fun z => l+1 ≤ z.1.card) := by
  have he : ConeMass.Chart.total G {u,v} = G.covariance u v := by
    rw [ConeMass.physical G hne]
    exact spin_cov G v u
  have hv : v ∈ ({u,v}:Finset V) := by simp
  rw [← he,ConeMass.total_eq G hv,ConeMass.disintegrate G hv,sum_filter,sum_filter]
  apply congrArg (· / G.Z^2)
  apply sum_congr rfl
  intro z _
  by_cases hm : mass G z = 0
  · simp [hm]
  by_cases hs : ConeMass.event G {u,v} v z
  · have hz := distance G z hm hp (hs.2.2 (show u ∈ ({u,v}:Finset V) by simp)) hl
    rw [ite_eq_left hs,ite_eq_left ⟨hs,hz⟩]
  simp [hs]

theorem covariance_penalty [Fintype V] [Fintype E] (G : Graph V E)
    (hk : ∀ e, 0 ≤ G.K e) (hh : ∀ t, G.h t = a) (ha : 0 ≤ a) (hab : a ≤ b)
    {u v : V} (hne : u ≠ v) {p : V → ℤ} (hp : Height G p)
    {l : ℕ} (hl : p v + l ≤ p u) :
    (profile G (fun _ => b)).covariance u v ≤
      ((cosh a/cosh b)^(l+1))^2 * G.covariance u v := by
  have hp' : Height (profile G (fun _ => b)) p := hp
  rw [covariance_on_large _ hne hp' hl,covariance_on_large _ hne hp hl]
  exact field_penalty G hk hh ha hab {u,v} _ (fun _ h => h)

theorem finite_field_decay (hk : 0 ≤ κ) (ha : 0 ≤ a) (hab : a ≤ b)
    (hx : x ≠ 0) {Λ : Finset Cubic} (hu : x ∈ Λ) (hv : (0:Cubic) ∈ Λ) :
    CAt b (cubicK κ) x 0 Λ ≤
      ((cosh a/cosh b)^((taxicab x).toNat+1))^2 * CAt a (cubicK κ) x 0 Λ := by
  let G := boxNet a (cubicK κ) Λ
  have hh : Height G (fun v => taxicab v.val) :=
    fun e he => cubic_step κ e.1.val e.2.val he
  have hl : taxicab 0 + ((taxicab x).toNat:ℤ) ≤ taxicab x := by
    rw [Int.toNat_of_nonneg (by unfold taxicab; positivity)]
    simp [taxicab]
  rw [same_box _ _ hu hv,same_box _ _ hu hv]
  exact covariance_penalty G (fun e => cubic_pos hk e.1.val e.2.val)
    (fun _ => rfl) ha hab (u:=⟨x,hu⟩) (v:=⟨0,hv⟩)
    (fun h => hx (congrArg Subtype.val h)) hh hl

theorem bulk_field_decay (hk : 0 ≤ κ) (ha : 0 ≤ a) (hab : a ≤ b) (hx : x ≠ 0) :
    C b (cubicK κ) x 0 ≤
      ((cosh a/cosh b)^((taxicab x).toNat+1))^2 * C a (cubicK κ) x 0 := by
  apply le_of_tendsto_of_tendsto (limit_C _ _ (ha.trans hab) (cubic_pos hk) x 0)
    ((limit_C _ _ ha (cubic_pos hk) x 0).const_mul _)
  filter_upwards [eventually_ge_atTop ({x,0}:Finset Cubic)] with Λ hΛ
  exact finite_field_decay hk ha hab hx (hΛ (by simp)) (hΛ (by simp))

end FieldParity.Local.Zero
#print axioms FieldParity.Local.Zero.covariance_on_large
#print axioms FieldParity.Local.Zero.covariance_penalty
#print axioms FieldParity.Local.Zero.finite_field_decay
#print axioms FieldParity.Local.Zero.bulk_field_decay
