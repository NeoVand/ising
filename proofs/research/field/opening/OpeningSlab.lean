import OpeningSeam
import Mathlib.Topology.MetricSpace.Basic

/-! Intermediate heights on an unwrapped path and the two-scale
transverse estimate. The transverse metric is that of the quotient,
before choosing representatives in the covering lattice. -/
noncomputable section
open IsingCover IsingCover.Graph FieldParity Finset
open scoped Classical
namespace Opening

variable {V E Y : Type*} {G : Graph V E} {z : V → ℤ} {f h : Mask E}
    {u v : V} {s n : ℤ} {A D : Finset V}

theorem Path.level (P : Path G h u v) (hz : Levels G z n f)
    (he : ∀ e, h e = true → f e = false ∧ G.src e ∈ A ∧ G.dst e ∈ A)
    (hu : u ∈ A) (ha : z u ≤ s) (hb : s ≤ z v) :
    ∃ x ∈ A, z x = s := by
  by_contra! hn
  have eq (a b : V) (k : Bool) (w : G.Walk (untwisted E) h a b k) :
      z a < s ↔ z b < s := by
    induction w with
    | nil => rfl
    | edge e hm =>
      obtain ⟨hf,ha,hb⟩ := he e hm
      have h₁ := hn _ ha
      have h₂ := hn _ hb
      have hr := hz.2 e
      simp only [hf,bit,ite_eq_right Bool.false_ne_true,mul_zero,add_zero] at hr
      omega
    | rev _ ih => exact ih.symm
    | join _ _ ih ij => exact ih.trans ij
  obtain ⟨k,w⟩ := P
  exact hb.not_gt ((eq u v k w).mp (lt_of_le_of_ne ha (hn _ hu)))

variable [PseudoMetricSpace Y] {t : V → Y} {ρ r : ℝ} {N : ℕ}

def Thin (z : V → ℤ) (t : V → Y) (D : Finset V) (ρ : ℝ) :=
  ∀ x ∈ D, ∀ y ∈ D, z x = z y → dist (t x) (t y) ≤ ρ

/-- A chain of chosen opposite ports, ordered bottom to top.
The path masks designate occupied bonds within each chosen piece. -/
structure Slabs (G : Graph V E) (z : V → ℤ) (t : V → Y) (f : Mask E)
    (D : Finset V) (u v : V) (ρ r : ℝ) (N : ℕ) where
  a : ℕ → V
  b : ℕ → V
  piece : ℕ → Finset V
  edges : ℕ → Mask E
  positive : 0 < N
  bottom : u ∈ D ∧ z u = z (a 0)
  top : v ∈ D ∧ z v = z (b (N-1))
  sub : ∀ i < N, piece i ⊆ D
  ports : ∀ i < N, a i ∈ piece i ∧ b i ∈ piece i
  cross : ∀ i < N, Path G (edges i) (a i) (b i)
  opened : ∀ i < N, ∀ e, edges i e = true →
    f e = false ∧ G.src e ∈ piece i ∧ G.dst e ∈ piece i
  cover : ∀ x ∈ D, ∃ i < N, z (a i) ≤ z x ∧ z x ≤ z (b i)
  diameter : ∀ i < N, ∀ x ∈ piece i, ∀ y ∈ piece i, dist (t x) (t y) ≤ r
  close : ∀ i < N, dist (t (a i)) (t (b i)) ≤ ρ
  next : ∀ i, i+1 < N → ∃ x ∈ D, ∃ y ∈ D,
    z (b i) = z x ∧ t x = t y ∧ z y = z (a (i+1))

variable (S : Slabs G z t f D u v ρ r N)

theorem Slabs.link (ht : Thin z t D ρ) (i : ℕ) (hi : i+1 < N) :
    dist (t (S.b i)) (t (S.a (i+1))) ≤ 2*ρ := by
  obtain ⟨x,hx,y,hy,he,hh,hg⟩ := S.next i hi
  have hj : i < N := by omega
  have hl := ht _ (S.sub i hj (S.ports i hj).2) _ hx he
  have hr := ht _ hy _ (S.sub _ hi (S.ports _ hi).1) hg
  rw [← hh] at hr
  exact (dist_triangle _ (t x) _).trans (by linarith)

theorem Slabs.start (ht : Thin z t D ρ) (i : ℕ) (hi : i < N) :
    dist (t u) (t (S.a i)) ≤ (1+3*(i:ℝ))*ρ := by
  induction i with
  | zero =>
    simpa using ht _ S.bottom.1 _ (S.sub _ hi (S.ports _ hi).1) S.bottom.2
  | succ i ih =>
    have hj : i < N := by omega
    have hl := S.link ht i hi
    have hr := S.close i hj
    apply (dist_triangle _ (t (S.a i)) _).trans
    push_cast
    linarith [dist_triangle (t (S.a i)) (t (S.b i)) (t (S.a (i+1))),ih hj]

include S in
theorem Slabs.drift (ht : Thin z t D ρ) : dist (t u) (t v) ≤ 3*N*ρ := by
  have h := S.positive
  have hi : N-1 < N := by omega
  have hl := S.start ht _ hi
  rw [Nat.cast_sub h,Nat.cast_one] at hl
  have hr := ht _ (S.sub _ hi (S.ports _ hi).2) _ S.top.1 S.top.2.symm
  apply (dist_triangle _ (t (S.a (N-1))) _).trans
  linarith [dist_triangle (t (S.a (N-1))) (t (S.b (N-1))) (t v),S.close _ hi]

include S in
theorem Slabs.radius (hz : Levels G z n f) (ht : Thin z t D ρ) (hρ : 0 ≤ ρ)
    (x : V) (hx : x ∈ D) : dist (t u) (t x) ≤ r + 3*N*ρ := by
  obtain ⟨i,hi,hx₁,hx₂⟩ := S.cover x hx
  obtain ⟨y,hy,he⟩ := (S.cross i hi).level hz (S.opened i hi)
    (S.ports i hi).1 hx₁ hx₂
  have hl := S.diameter i hi _ (S.ports i hi).1 y hy
  have hr := ht _ (S.sub i hi hy) _ hx he
  have hi' : (i:ℝ) + 1 ≤ N := by exact_mod_cast hi
  apply (dist_triangle _ (t (S.a i)) _).trans
  linarith [dist_triangle (t (S.a i)) (t y) (t x),S.start ht i hi,
    mul_le_mul_of_nonneg_right hi' hρ]

end Opening
#print axioms Opening.Path.level
#print axioms Opening.Slabs.link
#print axioms Opening.Slabs.start
#print axioms Opening.Slabs.drift
#print axioms Opening.Slabs.radius
