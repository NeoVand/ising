import SlabTorusLimit

/-! Estimates on an arbitrary rectangular cubic torus with arbitrary seam displacement. -/
noncomputable section
namespace FieldParity.Local.Zero
open Finset IsingCover Real Filter Topology IsingWind.Flat TilePressure
open FieldGlue.Box FieldGlue.Close
open scoped Classical
variable {κ h : ℝ} {t a b R d : ℕ} [NeZero t] [NeZero a] [NeZero b]


variable {c : ℝ} {r : ℕ}

theorem Certificate.boxOn (H : Certificate κ c r) (hk : 0 ≤ κ) (hp : 0 ≤ h)
    (Λ : Finset Cubic) (S : Finset (Λ × Λ)) :
    Control (onSet (boxNet h (cubicK κ) Λ) S) c := by
  let G := boxNet h (cubicK κ) Λ
  have hk' (i) : 0 ≤ G.K i := cubic_pos hk i.1.val i.2.val
  have he (i : Λ × Λ) : (onSet G S).K i ≤ G.K i := by
    change (if i ∈ S then G.K i else 0) ≤ G.K i
    split
    · exact le_rfl
    exact hk' i
  exact H.box Λ _ (onK G hk' S) he h hp

theorem Certificate.torusOn (H : Certificate κ c r) (hk : 0 ≤ κ) (hp : 0 ≤ h)
    (ht : 2*(r+2) < t) (ha : 2*(r+2) < a) (hb : 2*(r+2) < b) (w : Plane a b)
    (S : Finset (Edge t a b)) : Control (onSet (lattice t w κ h) S) c := by
  let G := lattice t w κ h
  have he (i : Edge t a b) : (onSet G S).K i ≤ κ := by
    change (if i ∈ S then κ else 0) ≤ κ
    split
    · exact le_rfl
    exact hk
  exact H.torus ht ha hb w _ (onK G (fun _ => hk) S) he h hp

theorem Certificate.surface (H : Certificate κ c r) (hk : 0 ≤ κ) (hp : 0 ≤ h)
    {A : Finset Cubic} (hd : ∀ y ∈ A, radius y + d ≤ R) :
    0 ≤ bulk h (cubicK κ) A - momentAt h (cubicK κ) A (cube R) ∧
    bulk h (cubicK κ) A - momentAt h (cubicK κ) A (cube R) ≤
      (sides R).card * edgeCost c d := by
  apply local_bulk _ (fun Ω _ => H.boxOn hk hp Ω) hp (cubic_pos hk)
    (fun y hy => (cube_mem R y).mpr (by have := hd y hy; omega))
    (sides_cover R) (p:=fun x => -radius x) (radius_step (κ:=κ))
  intro i hi y hy
  obtain ⟨hk',hn⟩ := hi
  rw [cube_mem,cube_mem] at hn
  have := hd y hy
  have hu := radius_step _ _ hk'
  omega

theorem Certificate.torus_moment (H : Certificate κ c r) (hk : 0 ≤ κ) (hp : 0 ≤ h)
    (ht : 2*(R+1) < t) (ha : 2*(R+1) < a) (hb : 2*(R+1) < b)
    (hr : r+1 ≤ R) (w : Plane a b) (o : Pt t a b)
    {A : Finset Cubic} (hd : ∀ u ∈ A, radius u + d + 1 ≤ R) :
    |avg (lattice t w κ h) (A.image (torusMove w o)) - bulk h (cubicK κ) A| ≤
      (sides R).card * edgeCost c d := by
  have hs := H.torusOn hk hp (show 2*(r+2) < t by omega)
    (show 2*(r+2) < a by omega) (show 2*(r+2) < b by omega) w
  exact torus_compare ht ha hb w o (edgeCost_pos _ _).le
    (by_size _ (fun _ => hk) (fun _ => hp) hs d) hd
    (H.surface hk hp (fun u hu => by have := hd u hu; omega))

theorem size_small (hc : 0 < c) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ d : ℕ in atTop, (sides (2*d)).card * edgeCost c d < ε := by
  apply surface_small (exp_pos _).le (exp_lt_one_iff.mpr (neg_lt_zero.mpr hc))
    (show 0 ≤ 2 * exp (1-c) by positivity) _ he
  intro d
  rw [edgeCost,←exp_nat_mul,mul_assoc,←exp_add]
  exact le_of_eq (by ring_nf)

theorem window_uniform_h (hk : 0 ≤ κ) (hs : Summable (two κ 0)) (A : Finset Cubic)
    {ε : ℝ} (he : 0 < ε) :
    ∃ L : ℕ, ∀ {t a b : ℕ} [NeZero t] [NeZero a] [NeZero b], L < t → L < a → L < b →
      ∀ (w : Plane a b) (o : Pt t a b), ∀ h : ℝ, 0 ≤ h →
        |avg (lattice t w κ h) (A.image (torusMove w o)) - bulk h (cubicK κ) A| < ε := by
  obtain ⟨r,c,H⟩ := (finite_iff hk).mp hs
  obtain ⟨d,hd,hf,hr⟩ := ((size_small H.pos he).and ((fit_depth A).and
    (eventually_gt_atTop r))).exists
  refine ⟨2*(2*d+1),?_⟩
  intro t a b _ _ _ ht ha hb w o h hp
  exact (H.torus_moment (d:=d) (A:=A) hk hp ht ha hb (by omega) w o
    (fun u hu => by have := hf u hu; omega)).trans_lt hd

theorem torusMoment_limit_of_finite (hk : 0 ≤ κ) (hs : Summable (two κ 0))
    (hp : 0 ≤ h) (A : Finset Cubic) :
    Tendsto (torusMoment κ h A) atTop (𝓝 (bulk h (cubicK κ) A)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨L,hL⟩ := window_uniform_h hk hs A he
  filter_upwards [eventually_gt_atTop L] with n hn
  have hv : n ≠ 0 := by omega
  let _ : NeZero n := ⟨hv⟩
  rw [Real.dist_eq,torusMoment,dite_eq_right hv]
  exact hL hn hn hn 0 0 h hp

theorem torusC_limit_of_finite (hk : 0 ≤ κ) (hs : Summable (two κ 0)) (hp : 0 ≤ h)
    (x : Cubic) : Tendsto (torusC κ h x) atTop (𝓝 (C h (cubicK κ) x 0)) :=
  torusC_of_moments κ h x (torusMoment_limit_of_finite hk hs hp)

end FieldParity.Local.Zero
#print axioms FieldParity.Local.Zero.Certificate.torus_moment
#print axioms FieldParity.Local.Zero.window_uniform_h
#print axioms FieldParity.Local.Zero.torusC_limit_of_finite

