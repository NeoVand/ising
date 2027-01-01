import CostBands
import Cover

/-!
# Disjoint radial crossings on the actual occupied graph

An exit path need not stay in a radial annulus. A cut argument trims the
path to a crossing witnessed inside a deterministic band. This fixes the
local events to which the buffered estimates can be applied.
-/

open IsingCover Finset
open scoped Classical
noncomputable section
namespace IsingCost.Bands
variable {V E : Type*} (G : Graph V E)

def SmallSteps (ω : Mask E) (f : V → ℝ) (u : ℝ) :=
  ∀ e, ω e = true → |f (G.src e) - f (G.dst e)| ≤ u

def layer (f : V → ℝ) (u L U : ℝ) : Spin V :=
  fun x => decide (L-u ≤ f x ∧ f x ≤ U+u)

def crossing (ω : Mask E) (f : V → ℝ) (u L U : ℝ) :=
  ∃ x y, L-u ≤ f x ∧ f x ≤ L ∧ U ≤ f y ∧ f y ≤ U+u ∧
    G.Linked (ω ⊓ G.onDis (layer f u L U)) x y

/-- If the endpoints bracket L and U, a subpath stays in the layer with
one step of slack and the two end values differ by at least U−L. -/
theorem trim {ω : Mask E} {f : V → ℝ} {u L U : ℝ} (hu : 0 ≤ u) (hl : L < U)
    (hs : SmallSteps G ω f u) {a b : V} (p : G.Linked ω a b)
    (ha : f a ≤ L) (hb : U ≤ f b) : crossing G ω f u L U := by
  by_contra hn
  let I := layer f u L U
  let τ := ω ⊓ G.onDis I
  let Live := fun x => f x ≤ L ∨ (f x ≤ U+u ∧
    ∃ i, L-u ≤ f i ∧ f i ≤ L ∧ G.Linked τ i x)
  have low (x : V) (hx : Live x) : f x < U := by
    rcases hx with hx|⟨h, i, h₁,h₂,h₃⟩
    · exact hx.trans_lt hl
    exact lt_of_not_ge fun k => hn ⟨i,x,h₁,h₂,k,h,h₃⟩
  have propagate (x y : V) (h : |f x-f y| ≤ u)
      (he : I x = true → I y = true → G.Linked τ x y)
      (hx : Live x) : Live y := by
    by_cases hyl : f y ≤ L
    · exact .inl hyl
    have hx' := low x hx
    have hxl : L-u ≤ f x := by linarith [(abs_le.mp h).1]
    have hyu : f y ≤ U+u := by linarith [(abs_le.mp h).1]
    have hxI : I x = true := by
      apply decide_eq_true
      exact ⟨hxl,by linarith⟩
    have hyI : I y = true := by
      apply decide_eq_true
      exact ⟨by linarith,hyu⟩
    obtain ⟨_,q⟩ := he hxI hyI
    refine .inr ⟨hyu,?_⟩
    rcases hx with h|⟨_,i,h₁,h₂,_,p⟩
    · exact ⟨x,hxl,h,_,q⟩
    · exact ⟨i,h₁,h₂,_,p.join q⟩
  let g : Spin V := fun x => decide (Live x)
  have hc : G.Cut (Graph.untwisted E) ω g := by
    intro e he
    have hp (hx : I (G.src e) = true) (hy : I (G.dst e) = true) :
        G.Walk (Graph.untwisted E) τ (G.src e) (G.dst e) false := by
      exact .edge e (by simp [τ,Graph.onDis,he,hx,hy])
    have hi : Live (G.src e) ↔ Live (G.dst e) :=
      ⟨propagate _ _ (hs e he) (fun hx hy => ⟨_,hp hx hy⟩),
       propagate _ _ (by rw [abs_sub_comm]; exact hs e he)
         (fun hy hx => ⟨_,(hp hx hy).rev⟩)⟩
    simp [g,hi,Graph.untwisted]
  obtain ⟨j,q⟩ := p
  have hc' : G.Cut (Graph.untwisted E) ω (fun _ => false) := fun _ _ => rfl
  have ha' : g a = true := decide_eq_true (show Live a from .inl ha)
  have hb' : g b = false := decide_eq_false (show ¬ Live b from fun k => (low b k).not_ge hb)
  have he := q.cut_value hc
  rw [← q.cut_value hc',ha',hb'] at he
  contradiction

def bandEvent (f : V → ℝ) (h u : ℝ) (i : ℕ) (ω : Mask E) :=
  crossing G ω f u (lo h u i) (hi h u i)

theorem band_width {f : V → ℝ} {h u : ℝ} {i : ℕ} {ω : Mask E}
    (hc : bandEvent G f h u i ω) :
    ∃ x y, h-4*u ≤ f y-f x ∧ G.Linked (ω ⊓ G.onDis (layer f u (lo h u i) (hi h u i))) x y := by
  obtain ⟨x,y,_,hx,hy,_,p⟩ := hc
  exact ⟨x,y,by linarith [width h u i],p⟩

/-- The two deterministic layers have a gap of 2u in radial coordinate. -/
theorem band_separation {f : V → ℝ} {h u : ℝ} (hh : 0 ≤ h) {i j : ℕ} (hij : i < j)
    {x y : V} (hx : layer f u (lo h u i) (hi h u i) x = true)
    (hy : layer f u (lo h u j) (hi h u j) y = true) :
    2*u ≤ f y - f x :=
  separated hh hij (of_decide_eq_true hx).2 (of_decide_eq_true hy).1

theorem hit_cross {ω : Mask E} {f : V → ℝ} {h u : ℝ} {M i : ℕ}
    (hh : 0 < h) (hu : 0 < u) (hl : 4*u < h) (hs : SmallSteps G ω f u)
    {r : ℕ → ℝ} (hsamp : ∀ j ≤ M, ∃ x y, |f x - (j:ℝ)*h| ≤ u ∧ |f y - r j| ≤ u ∧ G.Linked ω x y)
    (ht : Hit h M r i) : bandEvent G f h u i ω := by
  obtain ⟨j,hj,hp⟩ := ht
  obtain ⟨x,y,hx,hy,hxy⟩ := hsamp j hj
  have hl' : lo h u i < hi h u i := by linarith [width h u i]
  rcases bracket hh.le hu.le hx hy hp with ⟨hx,hy⟩|⟨hy,hx⟩
  · exact trim G hu.le hl' hs hxy hx hy
  · obtain ⟨_,p⟩ := hxy
    exact trim G hu.le hl' hs ⟨_,p.rev⟩ hy hx

/-- Local geometric input. For each point of the limiting piece a
nearby occupied path runs to a face port, accurate to u at either end.
No connectivity between the individual exit paths is required. -/
def Exits {B : Type*} [MetricSpace B] (P : Set B) (p : B) (F : Finset ℝ)
    (f : V → ℝ) (u : ℝ) (ω : Mask E) :=
  ∀ z ∈ P, ∃ t ∈ F, ∃ x y, |f x-dist p z| ≤ u ∧ |f y-t| ≤ u ∧ G.Linked ω x y

/-- A finite union over subsets of deterministic bands replaces the
original event. The count of subsets is independent of lattice spacing. -/
theorem force_bands {B : Type*} [MetricSpace B] {P : Set B} (hc : IsPreconnected P)
    {p q : B} (hp : p ∈ P) (hq : q ∈ P) {F : Finset ℝ}
    {M : ℕ} {h u ε : ℝ} (hh : 0 < h) (hu : 0 < u) (hl : 4*u < h)
    (he : M*h = dist p q) (hε : 4*F.card*h + 4*M*u < ε)
    {f : V → ℝ} {ω : Mask E} (hs : SmallSteps G ω f u) (hx : Exits G P p F f u ω) :
    ∃ I ⊆ (range M).filter (Safe h F), dist p q - ε < I.card*(h-4*u) ∧ ∀ i ∈ I, bandEvent G f h u i ω := by
  have hn (j : ℕ) : ∃ t ∈ F, ∃ x y, |f x - (min j M : ℕ)*h| ≤ u ∧
      |f y-t| ≤ u ∧ G.Linked ω x y := by
    obtain ⟨z,hz,hk⟩ := sample hc hp hq hh he (min j M) (min_le_right _ _)
    simpa only [hk] using hx z hz
  choose r hr hpath using hn
  have hk (j : ℕ) (hj : j ≤ M) :
      ∃ x y, |f x - (j:ℝ)*h| ≤ u ∧ |f y-r j| ≤ u ∧ G.Linked ω x y := by
    simpa only [min_eq_left hj] using hpath j
  refine ⟨_,?_,charge hh hu he hε (fun j _ => hr j),?_⟩
  · intro i hi
    exact mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hi).1).1,(mem_filter.mp hi).2⟩
  · exact fun _ hi => hit_cross G hh hu hl hs hk (mem_filter.mp (mem_filter.mp hi).1).2

end IsingCost.Bands

#print axioms IsingCost.Bands.trim
#print axioms IsingCost.Bands.band_width
#print axioms IsingCost.Bands.band_separation
#print axioms IsingCost.Bands.hit_cross
#print axioms IsingCost.Bands.force_bands
