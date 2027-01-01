import LocalOdd
import RenewShift

/-! A marked component carrying odd flux must visit every axial layer
of a sheared torus. Two opposite layers give a pair separated by
at least the integer part of half the period for every displacement lift. -/
noncomputable section
namespace FieldParity.Local.Zero
open Finset IsingCover IsingCover.Graph FieldGlue.Box TilePressure IsingWind.Flat
open scoped Fin.CommRing Classical

/-- Only the component of the specified representative needs a gauge.
There is no cardinality or injectivity restriction on this component. -/
theorem neutral_on_component {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
    (G : Graph V E) (a : Config V E) {f : Mask E} (ha : FieldParity.Empty G a)
    {r : V} (hr : Roots G a r) (g : Spin V)
    (hg : ∀ e, rep G a (G.src e) = r → rep G a (G.dst e) = r →
      f e = xor (g (G.src e)) (g (G.dst e))) :
    flux G a f (mark G a r) = 1 := by
  let x := fun v => g v && mark G a r v
  rw [← ha x]
  refine prod_congr rfl ?_
  rintro (v|e) _
  · by_cases h : rep G a v = r
    · simp [hr.2 v h,phase]
    · simp [left,right,twist,mark,x,h,phase,ε]
  · by_cases h : a (.inr e) = none
    · simp [h,phase]
    have he := edge_rep G a h
    by_cases hs : rep G a (G.src e) = r
    · have hd := he.symm.trans hs
      simp [twist,left,right,mark,x,hd,hs,hg e hs hd]
    · have hd : rep G a (G.dst e) ≠ r := by rwa [←he]
      simp [twist,left,right,mark,x,hs,hd]

theorem visits_layer {κ h : ℝ} {t r s : ℕ} [NeZero t] [NeZero r] [NeZero s]
    (w : Plane r s) (a : Config (Pt t r s) (Edge t r s))
    (ha : FieldParity.Empty (lattice t w κ h) a)
    {z : Pt t r s} (ho : z ∈ odd (lattice t w κ h) a (FieldGlue.Box.cut t r s))
    (b : Fin t) :
    ∃ p : Pt t r s, rep (lattice t w κ h) a p = z ∧ p.1 = b := by
  by_contra! hn
  obtain ⟨hr,hf⟩ := (mem_odd _ _ _ _).mp ho
  apply hf
  refine neutral_on_component _ _ ha hr (fun p => decide (p.1 < b)) ?_
  rintro ⟨p,i⟩ hp hq
  have hu := hn _ hq
  fin_cases i
  · change decide ((0 : Fin 3)=0 ∧ p.1+1=0) =
      xor (decide (p.1 < b)) (decide (p.1+1 < b))
    simpa using FieldGlue.Box.cross p.1 b (hn _ hp) hu
  · simp [FieldGlue.Box.cut,lattice,advance]; rfl
  · simp [FieldGlue.Box.cut,lattice,advance]; rfl

theorem half_cross {κ : ℝ} {t n m : ℕ} [NeZero t] [NeZero n] [NeZero m]
    (w : Plane n m) (a : Config (Pt t n m) (Edge t n m))
    (ha : FieldParity.Empty (lattice t w κ 0) a)
    (ho : (odd (lattice t w κ 0) a (FieldGlue.Box.cut t n m)).Nonempty) :
    ∃ x y : Pt t n m, x.1.val = 0 ∧ y.1.val = t/2 ∧
      y ∈ block (lattice t w κ 0) a x := by
  obtain ⟨z,hz⟩ := ho
  have hj := NeZero.pos t
  obtain ⟨x,hx,ex⟩ := visits_layer w a ha hz 0
  obtain ⟨y,hy,ey⟩ := visits_layer w a ha hz ⟨t/2,by omega⟩
  exact ⟨x,y,congrArg Fin.val ex,congrArg Fin.val ey,
    (mem_block _ _ _ _).mpr (hy.trans hx.symm)⟩

theorem half_far {t n m : ℕ} [NeZero t] [NeZero n] [NeZero m]
    (w : Plane n m) (x y : Pt t n m) (hx : x.1.val = 0) (hy : y.1.val = t/2)
    (u : Cubic) (he : torusMove w x u = y) : ((t/2:ℕ):ℤ) ≤ |u 0| := by
  have h := carry x.1 (u 0)
  have he' : x.1 + (u 0 : Fin t) = y.1 := congrArg Prod.fst he
  rw [he',hy,hx] at h
  push_cast at h
  rw [abs_eq_max_neg]
  by_cases hs : 0 ≤ wraps x.1 (u 0)
  · have hm := mul_nonneg (show (0:ℤ) ≤ (t:ℤ) by positivity) hs
    omega
  · have hm := mul_le_mul_of_nonneg_left (show wraps x.1 (u 0) ≤ -1 by omega)
      (show (0:ℤ) ≤ (t:ℤ) by positivity)
    omega

end FieldParity.Local.Zero
#print axioms FieldParity.Local.Zero.neutral_on_component
#print axioms FieldParity.Local.Zero.visits_layer
#print axioms FieldParity.Local.Zero.half_cross
#print axioms FieldParity.Local.Zero.half_far
