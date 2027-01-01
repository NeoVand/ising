import SlabTorusUniform

/-! Estimates on an arbitrary rectangular cubic torus with arbitrary seam displacement. -/
noncomputable section
namespace FieldParity.Local.Zero
open Finset IsingCover Real Filter Topology IsingWind.Flat TilePressure
open FieldGlue.Box FieldGlue.Close
open scoped Classical
variable {κ h : ℝ} {t a b R d : ℕ} [NeZero t] [NeZero a] [NeZero b]


theorem covariance_three {x y a b c e M : ℝ}
    (hc : |c-e| ≤ M) (hx : |x-a| ≤ M) (hy : |y-b| ≤ M)
    (ha : |a| ≤ 1) (hb : |y| ≤ 1) :
    |(c-x*y) - (e-a*b)| ≤ 3*M := by
  have hu : |(x-a)*y| ≤ M := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) hb).trans hx
  have hv : |a*(y-b)| ≤ M := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) ha).trans hy
  obtain ⟨hu₁,hu₂⟩ := abs_le.mp hu
  obtain ⟨hv₁,hv₂⟩ := abs_le.mp hv
  obtain ⟨hc₁,hc₂⟩ := abs_le.mp hc
  rw [abs_le]
  constructor <;> linarith

theorem torus_pair_identity (ht : 2*(R+1) < t) (ha : 2*(R+1) < a) (hb : 2*(R+1) < b)
    (w : Plane a b) (o : Pt t a b) (κ h : ℝ)
    {x y : Cubic} (hx : radius x ≤ R) (hy : radius y ≤ R)
    :
    (lattice t w κ h).covariance (torusMove w o x) (torusMove w o y) =
    avg (lattice t w κ h) ((pair x y).image (torusMove w o)) -
    avg (lattice t w κ h) (({x} : Finset Cubic).image (torusMove w o)) *
    avg (lattice t w κ h) (({y} : Finset Cubic).image (torusMove w o)) := by
  let G := lattice t w κ h
  let f := torusMove w o
  have he : (pair x y).image f = pair (f x) (f y) := by
    by_cases hxy : x = y
    · simp [hxy,pair]
    have hu : f x ≠ f y := fun hv => hxy (move_inj w o ht ha hb
      ((cube_mem _ _).mpr (by omega)) ((cube_mem _ _).mpr (by omega)) hv)
    simp [pair,hxy,hu]
  have hG : G.covariance (f x) (f y) =
      avg G (pair (f x) (f y)) - avg G {f x} * avg G {f y} := by
    simp only [avg,spinSum,Suscept.pair_eval,Graph.covariance,Graph.mean,Graph.moment]
    simp [monomial]
  rw [image_singleton,image_singleton,show (pair x y).image (torusMove w o) = _ from he]
  exact hG

theorem torus_three (ht : 2*(R+1) < t) (ha : 2*(R+1) < a) (hb : 2*(R+1) < b)
    (w : Plane a b) (o : Pt t a b) (hk : 0 ≤ κ) (hp : 0 ≤ h)
    {x y : Cubic} (hx : radius x + d + 1 ≤ R) (hy : radius y + d + 1 ≤ R)
    {M : ℝ} (hM : ∀ A : Finset Cubic, (∀ u ∈ A, radius u + d + 1 ≤ R) →
      |avg (lattice t w κ h) (A.image (torusMove w o)) - bulk h (cubicK κ) A| ≤ M) :
    |(lattice t w κ h).covariance (torusMove w o x) (torusMove w o y) -
      C h (cubicK κ) x y| ≤ 3*M := by
  let G := lattice t w κ h
  let f := torusMove w o
  have hp' : 0 ≤ avg G {f y} := gks₁ G (fun _ => hk) (fun _ => hp) _
  have h₀ : |avg G {f y}| ≤ 1 := by
    rw [abs_of_nonneg hp',avg]
    exact (div_le_one G.Z_pos).mpr ((le_abs_self _).trans (sum_bound _ _))
  have h₁ : |bulk h (cubicK κ) {x}| ≤ 1 := by
    have hm : 0 ≤ bulk h (cubicK κ) {x} := ge_of_tendsto
      (limit _ _ hp (cubic_pos hk) _) (Eventually.of_forall
        fun Λ => local_nonneg h _ hp (cubic_pos hk) _ Λ)
    rw [abs_of_nonneg hm]
    exact moment_le _ _ _
  have h₂ := hM (pair x y) (by
    unfold pair
    split
    · simp
    simp
    omega)
  have h₃ := hM {x} (by simpa using hx)
  have h₄ := hM {y} (by simpa using hy)
  rw [torus_pair_identity ht ha hb w o κ h (by omega) (by omega)]
  rw [image_singleton,image_singleton]
  rw [image_singleton] at h₃ h₄
  exact covariance_three h₂ h₃ h₄ h₁ h₀

theorem torus_free_cov (ht : 2*(R+1) < t) (ha : 2*(R+1) < a) (hb : 2*(R+1) < b)
    (w : Plane a b) (o : Pt t a b) (hk : 0 ≤ κ) (hp : 0 ≤ h)
    {x y : Cubic} (hx : radius x + d + 1 ≤ R) (hy : radius y + d + 1 ≤ R)
    {δ : ℝ} (hδ : 0 ≤ δ) (hs : Screened (lattice t w κ h) d δ) :
    |(lattice t w κ h).covariance (torusMove w o x) (torusMove w o y) -
      CAt h (cubicK κ) x y (cube R)| ≤ 2*((sides R).card * δ) := by
  have hM (A : Finset Cubic) := torus_free_compare (A:=A) ht ha hb w o hδ hs
  have h₀ (A : Finset (Pt t a b)) : avg (lattice t w κ h) A ≤ 1 := by
    unfold avg
    exact (div_le_one (Graph.Z_pos _)).mpr ((le_abs_self _).trans (sum_bound _ _))
  have h₂ := hM (pair x y) (by
    unfold pair
    split
    · simp
    simp
    omega)
  have h₃ := hM {x} (by simpa using hx)
  have h₄ := hM {y} (by simpa using hy)
  rw [torus_pair_identity ht ha hb w o κ h (by omega) (by omega)]
  exact abs_error h₃.1 h₃.2 h₄.1 h₄.2 (local_nonneg _ _ hp (cubic_pos hk) _ _)
    (local_nonneg _ _ hp (cubic_pos hk) _ _) (h₀ _) (h₀ _) h₂.1 h₂.2

theorem torus_cov_bound (ht : 2*(R+1) < t) (ha : 2*(R+1) < a) (hb : 2*(R+1) < b)
    (w : Plane a b) (o : Pt t a b) (hk : 0 ≤ κ) (hp : 0 ≤ h)
    {x y : Cubic} (hx : radius x + d + 1 ≤ R) (hy : radius y + d + 1 ≤ R) :
    |(lattice t w κ h).covariance (torusMove w o x) (torusMove w o y) -
      C h (cubicK κ) x y| ≤ 3*((sides R).card * cost h d) :=
  torus_three ht ha hb w o hk hp hx hy (fun _ => torus_moment ht ha hb w o hk hp)

theorem Certificate.torus_cov_bound {c : ℝ} {r : ℕ} (H : Certificate κ c r)
    (ht : 2*(R+1) < t) (ha : 2*(R+1) < a) (hb : 2*(R+1) < b)
    (hr : r+1 ≤ R) (w : Plane a b) (o : Pt t a b) (hk : 0 ≤ κ) (hp : 0 ≤ h)
    {x y : Cubic} (hx : radius x + d + 1 ≤ R) (hy : radius y + d + 1 ≤ R) :
    |(lattice t w κ h).covariance (torusMove w o x) (torusMove w o y) -
      C h (cubicK κ) x y| ≤ 3*((sides R).card * edgeCost c d) :=
  torus_three ht ha hb w o hk hp hx hy (fun _ => H.torus_moment hk hp ht ha hb hr w o)

end FieldParity.Local.Zero
#print axioms FieldParity.Local.Zero.torus_cov_bound
#print axioms FieldParity.Local.Zero.Certificate.torus_cov_bound

#print axioms FieldParity.Local.Zero.torus_free_cov
