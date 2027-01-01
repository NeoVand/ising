import OpeningSlab
import OpeningRegular

/-! Fine cuts at a specified level. The masks, ports and threshold are
allowed to depend on that level. None of those choices are retained in
the coarse repair record. -/
noncomputable section
open IsingCover IsingCover.Graph FieldParity Finset
open scoped Classical
namespace Opening
variable {V E X Y : Type*} {G : Graph V E} {z : V → ℤ} {f h : Mask E}
    {u v : V} {n : ℤ} {A D : Finset V}

theorem Path.size (P : Path G h u v) (hz : Levels G z n f)
    (he : ∀ e, h e = true → f e = false ∧ G.src e ∈ A ∧ G.dst e ∈ A)
    (hu : u ∈ A) (hv : v ∈ A) : |z u-z v| < (A.card:ℤ) := by
  have hm : Icc (min (z u) (z v)) (max (z u) (z v)) ⊆ A.image z := by
    intro s hs
    rw [mem_Icc] at hs
    apply mem_image.mpr
    rcases le_total (z u) (z v) with hl|hl
    · rw [min_eq_left hl,max_eq_right hl] at hs
      exact P.level hz he hu hs.1 hs.2
    · rw [min_eq_right hl,max_eq_left hl] at hs
      obtain ⟨_,w⟩ := P
      exact (Path.level (u := v) (v := u) (h := h) ⟨_,w.rev⟩ hz he hv hs.1 hs.2)
  have hh := (card_le_card hm).trans card_image_le
  rw [Int.card_Icc] at hh
  by_cases hl : z v ≤ z u
  · rw [abs_of_nonneg (sub_nonneg.mpr hl)]
    omega
  · rw [abs_of_neg (sub_neg.mpr (lt_of_not_ge hl))]
    omega

variable [PseudoMetricSpace Y] {t : V → Y} {ρ r : ℝ} {N : ℕ}

def Fine (G : Graph V E) (z : V → ℤ) (t : V → Y) (n : ℤ)
    (D : Finset V) (ρ : ℝ) : Prop :=
  ∀ s : ℤ, ∃ A : Finset V, ∃ M : ℕ, ∃ (z' : V → ℤ) (f' : Mask E), Levels G z' n f' ∧
    (∀ x ∈ A, ∀ y ∈ A, dist (t x) (t y) ≤ ρ) ∧
    ∀ x ∈ D, z x = s → x ∉ A →
      ∃ (C : Finset V) (h : Mask E) (v : V), x ∈ C ∧ v ∈ C ∧ C.card ≤ M ∧
      (M:ℤ) ≤ |z' x - z' v| ∧ Path G h x v ∧
      ∀ e, h e = true → f' e = false ∧ G.src e ∈ C ∧ G.dst e ∈ C

theorem Fine.thin (H : Fine G z t n D ρ) : Thin z t D ρ := by
  intro x hx y hy he
  obtain ⟨A,M,z',f',hz,hA,h⟩ := H (z x)
  have hs (d : V) (hd : d ∈ D) (he : z d = z x) : d ∈ A := by
    by_contra hh
    obtain ⟨C,m,v,hu,hv,hc,hl,hp,ho⟩ := h d hd he hh
    have := hp.size hz ho hu hv
    omega
  exact hA x (hs x hx rfl) y (hs y hy he.symm)

variable [NormedAddCommGroup X] {p : V → X} {w : X}

theorem Slabs.narrow (S : Slabs G z t f D u v ρ r N) (hz : Levels G z n f)
    (ht : Thin z t D ρ) (hρ : 0 ≤ ρ) (hN : 3*N*ρ ≤ r)
    (hw : ‖w‖ = dist (t u) (t v)) (hp : ∀ x ∈ D, ‖p x‖ = dist (t u) (t x)) :
    Narrow p w r D := by
  refine ⟨hw.trans_le ((S.drift ht).trans hN),fun x hx => ?_⟩
  rw [hp x hx]
  linarith [S.radius hz ht hρ x hx]

end Opening
#print axioms Opening.Path.size
#print axioms Opening.Fine.thin
#print axioms Opening.Slabs.narrow
