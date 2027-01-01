import RenewBins

/-! The cap comparison from finite samples of physical patterns. Both
caps may have infinitely many possible shapes. Only the finite images
of the patterns being summed are used. -/
noncomputable section
open Finset Real IsingBand WindingBand IsingCyclic Filter Topology
open scoped Classical
namespace FieldParity.Local.Renew
variable {p : Pole.Law} {a c m κ h : ℝ}
open TilePressure IsingWind.Flat
variable {A : Type} {B n : ℕ} {D : ℝ} {E : Alphabet A B}
variable {P : E.Physical κ h m}

structure Cap (c D : ℝ) where
  X : Type
  ht : X → ℕ
  w : X → ℝ
  nonneg : ∀ x, 0 ≤ w x
  tail : ∀ i (s : Finset X), (∑ z ∈ s with ht z = i, w z) ≤ D * rate c i

abbrev Ax (n : ℕ) := Source (n • axis 0)

def sourceWt (κ h m : ℝ) (n : ℕ) (z : Ax n) := z.val.weight κ h * exp (m*n)

/-- The bounded price of joining two caps can be absorbed into either
cap's weight. The empty middle carries the formal weight one. -/
structure Cuts (P : E.Physical κ h m) (n : ℕ) (c D : ℝ) where
  L : Cap c D
  R : Cap c D
  good : Ax n → Prop
  left : Ax n → L.X
  right : Ax n → R.X
  middle : Ax n → List A
  unique : ∀ x y, good x → good y → left x = left y →
    middle x = middle y → right x = right y → x = y
  height : ∀ x, good x →
    L.ht (left x) + ((middle x).map E.height).sum + R.ht (right x) = n
  join : ∀ x, good x → sourceWt κ h m n x ≤
    L.w (left x) * (E.F P.encode κ h m (middle x) * R.w (right x))
  rare : ∀ s : Finset (Ax n), (∀ x ∈ s, ¬ good x) →
    (∑ x ∈ s, sourceWt κ h m n x) ≤ D * rate c n

namespace Cuts
variable (Q : Cuts P n c D)

abbrev Triple := Q.L.X × List A × Q.R.X
abbrev Label := Σ _i : ℕ, Σ _j : ℕ, Q.Triple

def group (s : Finset (Ax n)) (i j : ℕ) :=
  ((s.image Q.left).filter fun x => Q.L.ht x = i) ×ˢ E.bin j ×ˢ
    ((s.image Q.right).filter fun y => Q.R.ht y = n-i-j)

def value (z : Q.Triple) :=
  Q.L.w z.1 * (E.F P.encode κ h m z.2.1 * Q.R.w z.2.2)

def catalog (s : Finset (Ax n)) :=
  (range (n+1)).sigma fun i => (range (n-i+1)).sigma fun j => Q.group s i j

def tag (x : Ax n) : Q.Label :=
  ⟨Q.L.ht (Q.left x),((Q.middle x).map E.height).sum,Q.left x,Q.middle x,Q.right x⟩

theorem injection (hk : 0 ≤ κ) (hh : 0 ≤ h) (s : Finset (Ax n))
    (hs : ∀ x ∈ s, Q.good x) :
    (∑ x ∈ s, sourceWt κ h m n x) ≤ ∑ z ∈ Q.catalog s, Q.value z.2.2 := by
  apply sum_le_sum_of_injOn Q.tag
  · intro x hx y hy he
    have hv : (Q.left x,Q.middle x,Q.right x) = (Q.left y,Q.middle y,Q.right y) :=
      congrArg (fun z : Q.Label => z.2.2) he
    exact Q.unique x y (hs x hx) (hs y hy) (congrArg Prod.fst hv)
      (congrArg (fun z => z.2.1) hv) (congrArg (fun z => z.2.2) hv)
  · intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    have he := Q.height x (hs x hx)
    simp only [catalog,group,tag,mem_sigma,mem_range,mem_product,mem_filter,E.mem_bin]
    exact ⟨by omega,by omega,⟨mem_image_of_mem _ hx,trivial⟩,trivial,mem_image_of_mem _ hx,by omega⟩
  · exact fun x hx => Q.join x (hs x hx)
  exact fun z _ _ => mul_nonneg (Q.L.nonneg _) (mul_nonneg (P.F_nonneg hk hh _) (Q.R.nonneg _))

theorem group_bound (hk : 0 ≤ κ) (hh : 0 ≤ h) (s : Finset (Ax n)) (i j : ℕ) :
    (∑ z ∈ Q.group s i j, Q.value z) ≤
      D^2 * (rate c i * (P.whole j * rate c (n-i-j))) := by
  have hw : 0 ≤ P.whole j := by
    rw [← P.bin_sum]
    exact sum_nonneg fun _ _ => P.F_nonneg hk hh _
  have he : 0 ≤ ∑ z ∈ s.image Q.right with Q.R.ht z = n-i-j, Q.R.w z :=
    sum_nonneg fun _ _ => Q.R.nonneg _
  have hl := Q.L.tail i (s.image Q.left)
  have hr := Q.R.tail (n-i-j) (s.image Q.right)
  have hd := (show 0 ≤ ∑ z ∈ s.image Q.left with Q.L.ht z = i, Q.L.w z from
    sum_nonneg fun _ _ => Q.L.nonneg _).trans hl
  simp only [group,value,sum_product,← mul_sum,← sum_mul,P.bin_sum]
  apply (mul_le_mul hl (mul_le_mul_of_nonneg_left hr hw) (mul_nonneg hw he) hd).trans_eq
  ring

include Q in
theorem cost (hk : 0 ≤ κ) (hh : 0 ≤ h) (s : Finset (Ax n)) :
    (∑ x ∈ s, sourceWt κ h m n x) ≤
      D * rate c n + D^2 * conv (rate c) (conv P.whole (rate c)) n := by
  let T := s.filter Q.good
  rw [← sum_sdiff (show T ⊆ s from filter_subset _ _)]
  apply add_le_add
  · exact Q.rare _ fun x hx h => (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨(mem_sdiff.mp hx).1,h⟩)
  apply (Q.injection hk hh T (fun _ hx => (mem_filter.mp hx).2)).trans
  simp only [catalog,sum_sigma,conv,mul_sum]
  exact sum_le_sum fun i _ => sum_le_sum fun j _ => Q.group_bound hk hh T i j

end Cuts

theorem ends_of_cuts (hk : 0 ≤ κ) (hh : 0 < h) (hd : 1 ≤ D)
    (H : ∀ n, 0 < n → Nonempty (Cuts P n c D)) : P.Ends c (D^2) := by
  intro n
  by_cases hn : n = 0
  · subst n
    apply (mul_le_mul_of_nonneg_right (step_bound hk hh.le _) (exp_pos _).le).trans
    simp [conv,rate,Alphabet.Physical.whole]
    nlinarith
  have he : n • axis 0 ≠ 0 := by
    intro h'
    have := congrFun h' 0
    simp [axis] at this
    exact hn this
  obtain ⟨Q⟩ := H n (Nat.pos_of_ne_zero hn)
  have ht : HasSum (sourceWt κ h m n) (C h (cubicK κ) (n • axis 0) 0 * exp (m*n)) :=
    (bulk_components hk hh he).mul_right _
  apply le_of_tendsto ht
  filter_upwards with s
  apply (Q.cost hk hh.le s).trans
  rw [mul_add (D^2)]
  exact add_le_add (mul_le_mul_of_nonneg_right (by nlinarith : D ≤ D^2)
    (rate_pos _ _).le) le_rfl

end FieldParity.Local.Renew
#print axioms FieldParity.Local.Renew.Cuts.injection
#print axioms FieldParity.Local.Renew.Cuts.cost
#print axioms FieldParity.Local.Renew.ends_of_cuts
