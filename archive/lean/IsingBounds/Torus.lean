import IsingBounds.LocalDefs
import IsingBounds.Finite
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Pi

/-!
# The actual cubic tori

Box number L has side L+3. Its vertices are triples modulo the side,
enumerated by an arbitrary equivalence with a finite initial segment.
The product defining the activity uses one positively oriented edge per
coordinate and site. Translating the reduction map gives a chart at
every vertex and proves the cubic-family condition.
-/
noncomputable section
open Finset Filter
namespace IsingBounds.Torus
open Local

abbrev Vertex (L : ℕ) := Fin 3 → ZMod (L+3)

def size (L : ℕ) : ℕ := Fintype.card (Vertex L)

theorem size_eq (L : ℕ) : size L = (L+3)^3 := by
  simp only [size, Vertex, Fintype.card_fun, Fintype.card_fin, ZMod.card]

theorem size_pos (L : ℕ) : 0 < size L := Fintype.card_pos

def label (L : ℕ) : Vertex L ≃ Fin (size L) := Fintype.equivFin _

def reduce (L : ℕ) (x : Site) : Vertex L := fun j => (x j : ZMod (L+3))

def direction (L : ℕ) (i : Fin 3) : Vertex L := reduce L (step i)

theorem direction_ne (L : ℕ) (i : Fin 3) : direction L i ≠ 0 := by
  have : Fact (1 < L+3) := ⟨by omega⟩
  intro he
  have h := congrFun he i
  simp [direction, reduce, step] at h

theorem label_ne (L : ℕ) (v : Vertex L) (i : Fin 3) :
    label L v ≠ label L (v + direction L i) :=
  fun h => direction_ne L i (left_eq_add.mp ((label L).injective h))

def bond {N : ℕ} (u : ℝ) (a b : Fin N) (S : Finset (Fin N)) : ℝ :=
  if a ∈ S ↔ b ∈ S then 1 else u

/-- Product over all directed positive-coordinate bonds, one representative
for every undirected nearest-neighbor bond. -/
def activity (u : ℝ) (L : ℕ) (S : Finset (Fin (size L))) : ℝ :=
  ∏ i : Fin 3, ∏ v : Vertex L, bond u (label L v) (label L (v + direction L i)) S

private theorem ferro_product {N : ℕ} {ι : Type} (I : Finset ι)
    (a b : ι → Fin N) (hne : ∀ i, a i ≠ b i)
    {u : ℝ} (hu : 0 ≤ u) (hu1 : u ≤ 1) :
    Ferro (fun S => ∏ i ∈ I, bond u (a i) (b i) S) := by
  classical
  induction I using Finset.induction_on with
  | empty => simpa using (Ferro.base (N := N))
  | @insert k I hk ih =>
    convert ih.edge (a k) (b k) (hne k) u hu hu1 using 1
    funext S
    rw [prod_insert hk, mul_comm]
    rfl

theorem activity_ferro {u : ℝ} (hu : 0 ≤ u) (hu1 : u ≤ 1) (L : ℕ) :
    Ferro (activity u L) := by
  have h := ferro_product (univ : Finset (Fin 3 × Vertex L))
    (fun p => label L p.2) (fun p => label L (p.2 + direction L p.1))
    (fun p => label_ne L p.2 p.1) hu hu1
  convert h using 1
  funext S
  rw [Fintype.prod_prod_type]
  rfl

/-- The cube family for a strictly positive bond weight at most one. -/
def boxes (u : ℝ) (hu : 0 < u) (hu1 : u ≤ 1) (L : ℕ) : Box :=
  (activity_ferro hu.le hu1 L).box (size_pos L)

theorem boxes_size (u : ℝ) (hu : 0 < u) (hu1 : u ≤ 1) (L : ℕ) :
    (boxes u hu hu1 L).size = (L+3)^3 := size_eq L

theorem boxes_activity (u : ℝ) (hu : 0 < u) (hu1 : u ≤ 1) (L : ℕ) :
    (boxes u hu hu1 L).activity = activity u L := rfl

private def factor {N : ℕ} (u : ℝ) (S : Finset (Fin N)) (w : Fin N) :=
  if w ∈ S then u⁻¹ else u

private theorem bond_insert {N : ℕ} {u : ℝ} (hu : 0 < u)
    {a b c : Fin N} {S : Finset (Fin N)} (hc : c ∉ S) (hne : a ≠ b) :
    bond u a b (insert c S) = bond u a b S *
      ((if a = c then factor u S b else 1) * (if b = c then factor u S a else 1)) := by
  by_cases ha : a = c
  · subst a
    by_cases hb : b ∈ S <;> simp [bond, factor, hc, hb, hne.symm, hu.ne']
  by_cases hb : b = c
  · subst b
    by_cases h : a ∈ S <;> simp [bond, factor, h, hc, ha, hu.ne']
  simp [bond, ha, hb]

private theorem axis_insert {u : ℝ} (hu : 0 < u) (L : ℕ) (i : Fin 3)
    (v : Vertex L) (S : Finset (Fin (size L))) (hv : label L v ∉ S) :
    (∏ w, bond u (label L w) (label L (w + direction L i)) (insert (label L v) S)) =
    (∏ w, bond u (label L w) (label L (w + direction L i)) S) *
      (factor u S (label L (v + direction L i)) * factor u S (label L (v - direction L i))) := by
  have he (w : Vertex L) := bond_insert hu hv (label_ne L w i)
  simp only [he, Equiv.apply_eq_iff_eq, ← eq_sub_iff_add_eq]
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib,
    Fintype.prod_ite_eq' v (fun w => factor u S (label L (w + direction L i))),
    Fintype.prod_ite_eq' (v - direction L i) (fun w => factor u S (label L w))]

theorem activity_insert {u : ℝ} (hu : 0 < u) (L : ℕ) (v : Vertex L)
    (S : Finset (Fin (size L))) (hv : label L v ∉ S) :
    activity u L (insert (label L v) S) = activity u L S *
      ∏ i : Fin 3, factor u S (label L (v + direction L i)) *
        factor u S (label L (v - direction L i)) := by
  unfold activity
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl (fun i _ => axis_insert hu L i v S hv)

/-- Translate reduction modulo the side by the chosen center. -/
def chart (L : ℕ) (v : Fin (size L)) (x : Site) : Fin (size L) :=
  label L ((label L).symm v + reduce L x)

@[simp] theorem chart_zero (L : ℕ) (v : Fin (size L)) : chart L v 0 = v := by
  have hz : reduce L 0 = 0 := by ext i; simp [reduce]
  simp [chart, hz]

theorem chart_cost {u : ℝ} (hu : 0 < u) (L : ℕ) (v : Fin (size L)) (x : Site)
    (S : Finset (Fin (size L))) (hx : chart L v x ∉ S) :
    activity u L (insert (chart L v x) S) =
      activity u L S * cost u x (observe (chart L v) S) := by
  have hplus (i : Fin 3) : reduce L (x + step i) = reduce L x + direction L i := by
    funext j
    simp [reduce, direction]
  have hminus (i : Fin 3) : reduce L (x - step i) = reduce L x - direction L i := by
    funext j
    simp [reduce, direction]
  rw [chart, activity_insert hu L _ _ hx]
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  simp [factor, observe, chart, hplus, hminus, add_assoc, add_sub_assoc]

/-- A finite set of coordinate differences is eventually smaller than a period. -/
theorem reduce_inj (T : Finset Site) :
    ∀ᶠ L in atTop, Set.InjOn (reduce L) ↑T := by
  have h : ∀ᶠ L : ℕ in atTop, ∀ x ∈ T, ∀ y ∈ T, ∀ i : Fin 3, (y i - x i).natAbs < L := by
    refine (eventually_all_finset T).mpr ?_
    intro x _
    refine (eventually_all_finset T).mpr ?_
    intro y _
    exact eventually_all.mpr (fun i => eventually_gt_atTop (y i - x i).natAbs)
  filter_upwards [h] with L hL
  intro x hx y hy hxy
  funext i
  by_contra hne
  have hd := (ZMod.intCast_eq_intCast_iff_dvd_sub (x i) (y i) (L+3)).mp (congrFun hxy i)
  have hlt := hL x hx y hy i
  have hle := Nat.le_of_dvd (Int.natAbs_pos.mpr (sub_ne_zero.mpr (Ne.symm hne)))
    (Int.natAbs_dvd_natAbs.mpr hd)
  rw [Int.natAbs_natCast] at hle
  omega

theorem chart_inj (T : Finset Site) :
    ∀ᶠ L in atTop, ∀ v : Fin (size L), Set.InjOn (chart L v) ↑T := by
  filter_upwards [reduce_inj T] with L hL
  intro v x hx y hy hxy
  exact hL hx hy (add_left_cancel ((label L).injective hxy))

/-- Tori with physical bond weight `u ∈ (0,1]` satisfy the locality hypothesis. -/
theorem cubicFamily (u : ℝ) (hu : 0 < u) (hu1 : u ≤ 1) :
    CubicFamily (boxes u hu hu1) u := by
  intro T
  filter_upwards [chart_inj T] with L hL
  intro v
  exact ⟨chart L v, chart_zero L v, hL v, fun x _ S hx => chart_cost hu L v x S hx⟩

/-- Family indexed by the reduced coupling instead of a bond weight. -/
def cubes (K : ℝ) (hK : 0 ≤ K) : ℕ → Box :=
  boxes (Real.exp (-2*K)) (Real.exp_pos _) (Real.exp_le_one_iff.mpr (by linarith))

theorem cubes_cubicFamily (K : ℝ) (hK : 0 ≤ K) :
    CubicFamily (cubes K hK) (Real.exp (-2*K)) :=
  cubicFamily (Real.exp (-2*K)) (Real.exp_pos _) (Real.exp_le_one_iff.mpr (by linarith))

end IsingBounds.Torus
