import SlabTorusFace

/-! Estimates on an arbitrary rectangular cubic torus with arbitrary seam displacement. -/
noncomputable section
namespace FieldParity.Local.Zero
open Finset IsingCover Real Filter Topology IsingWind.Flat TilePressure
open FieldGlue.Box FieldGlue.Close
open scoped Classical
variable {κ h : ℝ} {t a b R d : ℕ} [NeZero t] [NeZero a] [NeZero b]


section
variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

def Screened (G : Graph V E) (d : ℕ) (δ : ℝ) :=
  ∀ (A : Finset V) (S T : Finset E), (∀ i ∈ T, Apart G A (foot G i) d) →
    0 ≤ avg (onSet G (S ∪ T)) A - avg (onSet G S) A ∧
    avg (onSet G (S ∪ T)) A - avg (onSet G S) A ≤ T.card * δ

theorem by_field (G : Graph V E) (hk : ∀ i, 0 ≤ G.K i)
    (hp : 0 ≤ h) (hh : ∀ v, h ≤ G.h v) (d : ℕ) : Screened G d (cost h d) := by
  intro A S T hd
  have ht := FieldParity.Local.response G hk hp hh S T A (fun _ => d) hd
  rwa [sum_const,nsmul_eq_mul] at ht

theorem by_size {c : ℝ} (G : Graph V E) (hk : ∀ i, 0 ≤ G.K i)
    (hh : ∀ v, 0 ≤ G.h v) (hs : ∀ S, Control (onSet G S) c) (d : ℕ) :
    Screened G d (edgeCost c d) := by
  intro A S T hd
  have ht := response hs hk hh S T A (fun _ => d) hd
  rwa [sum_const,nsmul_eq_mul] at ht

end

variable (ht : 2*(R+1) < t) (ha : 2*(R+1) < a) (hb : 2*(R+1) < b)
  (w : Plane a b) (o : Pt t a b) {A : Finset Cubic}

include ht ha hb in
theorem torus_free_compare {δ : ℝ} (hp : 0 ≤ δ) (hs : Screened (lattice t w κ h) d δ)
    (hd : ∀ u ∈ A, radius u + d + 1 ≤ R)
    : 0 ≤ avg (lattice t w κ h) (A.image (torusMove w o)) - momentAt h (cubicK κ) A (cube R) ∧
      avg (lattice t w κ h) (A.image (torusMove w o)) - momentAt h (cubicK κ) A (cube R) ≤
        (sides R).card * δ := by
  let H := tile_chart ht ha hb w o κ h
  let B := cube_buffer hd
  let U := A.subtype (· ∈ cube R)
  have he : A ⊆ cube R := B.subset
  have hr : U.map H.e = A.image (torusMove w o) := by
    ext u
    rw [Finset.mem_map,mem_image]
    constructor
    · rintro ⟨v,hv,rfl⟩
      exact ⟨v.val,mem_subtype.mp hv,rfl⟩
    rintro ⟨x,hx,rfl⟩
    exact ⟨⟨x,he hx⟩,mem_subtype.mpr hx,rfl⟩
  have hy (u) (h₁ : u ∈ U) : (d:ℤ)+1 ≤ H.push B.q (H.e u) := by
    rw [FieldGlue.Close.Chart.push_image]
    exact le_trans (by omega : (d:ℤ)+1 ≤ (d:ℤ)+2) (B.high _ (mem_subtype.mp h₁))
  have hx := patch_compare H.patch (h:=h) (fun _ => rfl) U (hs _) (H.push_height B)
    (H.push_out _) hy
  rw [hr] at hx
  have hcard := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (tile_wall ht ha hb w o κ h)) hp
  rw [momentAt,ite_eq_left he]
  exact ⟨hx.1,hx.2.trans hcard⟩

include ht ha hb in
theorem torus_compare {δ : ℝ} (hp : 0 ≤ δ) (hs : Screened (lattice t w κ h) d δ)
    (hd : ∀ u ∈ A, radius u + d + 1 ≤ R)
    (hu : 0 ≤ bulk h (cubicK κ) A - momentAt h (cubicK κ) A (cube R) ∧
      bulk h (cubicK κ) A - momentAt h (cubicK κ) A (cube R) ≤ (sides R).card * δ) :
    |avg (lattice t w κ h) (A.image (torusMove w o)) - bulk h (cubicK κ) A| ≤
      (sides R).card * δ := by
  have hx := torus_free_compare ht ha hb w o hp hs hd
  rw [abs_le]
  constructor <;> linarith only [hu.1,hu.2,hx.1,hx.2]

include ht ha hb in
theorem torus_moment (hk : 0 ≤ κ) (hp : 0 ≤ h)
    (hd : ∀ u ∈ A, radius u + d + 1 ≤ R) :
    |avg (lattice t w κ h) (A.image (torusMove w o)) - bulk h (cubicK κ) A| ≤
      (sides R).card * cost h d := by
  exact torus_compare ht ha hb w o (cost_pos _ _).le
    (by_field _ (fun _ => hk) hp (fun _ => le_rfl) d) hd
    (surface_bound hk hp (fun u hu => by have := hd u hu; omega))

end FieldParity.Local.Zero
#print axioms FieldParity.Local.Zero.torus_compare
#print axioms FieldParity.Local.Zero.torus_moment

#print axioms FieldParity.Local.Zero.torus_free_compare
