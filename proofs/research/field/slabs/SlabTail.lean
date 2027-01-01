import SlabPort

/-! Slab estimates for the physical cubic lattice. -/
noncomputable section
namespace FieldParity.Local.Slabs
open IsingCover Finset Real Filter Topology IsingWind.Flat TilePressure
open scoped Classical
variable {κ h : ℝ}

structure Task where
  sources : Finset Cubic
  port : Cubic
  size : ℕ

def Works (D : Finset Cubic) : List Task → List Pattern → Prop
  | [], [] => True
  | a::as, P::ps => (Piece a.sources P ∧ Disjoint D P.sites ∧
      a.port ∈ P.sites ∧ a.size ≤ P.sites.card) ∧ Works (D ∪ P.sites) as ps
  | _, _ => False

def penalty (h : ℝ) (s : ℕ) := 2 / (1 + cosh (2*h)^s)

def bill (h : ℝ) : List Task → ℝ
  | [] => 1
  | a::as => penalty h a.size * bill h as

def joint (κ h : ℝ) (D : Finset Cubic) : List Pattern → ℝ
  | [] => tau κ h D ^ 2
  | P::ps => atom κ P * joint κ h (D ∪ P.sites) ps

def start : List Pattern → Pattern
  | [] => ⟨∅,fun _ => none,fun _ h => (h rfl).elim⟩
  | P::_ => P

theorem bill_pos (h : ℝ) (as : List Task) : 0 < bill h as := by
  induction as with
  | nil => exact zero_lt_one
  | cons a as ih =>
    have h₀ := cosh_pos (2*h)
    rw [bill,penalty]
    positivity

theorem nonnegative (hk : 0 ≤ κ) (h : ℝ) (D : Finset Cubic) (ps : List Pattern) :
    0 ≤ joint κ h D ps := by
  induction ps generalizing D with
  | nil => exact sq_nonneg _
  | cons p ps ih => exact mul_nonneg (atom_nonneg hk _) (ih _)

theorem fiber_sum {I J : Type} (F : Finset I) (f : I → J)
    (w : I → ℝ) (b : J → ℝ)
    (hf : ∀ j ∈ F.image f, ∑ i ∈ F with f i = j, w i ≤ b j) :
    ∑ i ∈ F, w i ≤ ∑ j ∈ F.image f, b j := by
  rw [←sum_fiberwise_of_maps_to (t:=F.image f) (g:=f)
    (fun _ h => mem_image_of_mem f h) w]
  exact sum_le_sum hf

theorem tails (hk : 0 ≤ κ) (hh : 0 ≤ h) (D : Finset Cubic) (as : List Task)
    (F : Finset (List Pattern)) (hf : ∀ ps ∈ F, Works D as ps) :
    ∑ ps ∈ F, joint κ h D ps ≤ tau κ h D ^ 2 * bill h as := by
  induction as generalizing D F with
  | nil =>
    have hu : F ⊆ {[]} := by
      rintro (_|⟨p,ps⟩) hp
      · exact mem_singleton_self _
      exact (hf _ hp).elim
    rw [bill,mul_one]
    exact (sum_le_sum_of_subset_of_nonneg hu (fun _ _ _ => nonnegative hk _ _ _)).trans_eq
      (sum_singleton _ _)
  | cons a as ih =>
    have ha (p) (hp : p ∈ F.image start) :
        Piece a.sources p ∧ Disjoint D p.sites ∧ a.port ∈ p.sites ∧ a.size ≤ p.sites.card := by
      obtain ⟨ps,hps,rfl⟩ := mem_image.mp hp
      cases ps with
      | nil => exact (hf _ hps).elim
      | cons p ps => exact (hf _ hps).1
    apply le_trans (fiber_sum F start (joint κ h D) (fun p =>
      atom κ p * tau κ h (D ∪ p.sites)^2 * bill h as) ?_)
    · rw [← sum_mul,bill,←mul_assoc]
      exact mul_le_mul_of_nonneg_right (through hk hh D a.sources a.port a.size _ ha)
        (bill_pos h _).le
    intro p hp
    let U := F.filter (fun ps => start ps = p)
    have hU (ps) (hs : ps ∈ U) :
        ps = p::ps.tail ∧ Works (D ∪ p.sites) as ps.tail := by
      obtain ⟨hs,hp⟩ := mem_filter.mp hs
      cases ps with
      | nil => exact (hf _ hs).elim
      | cons q ps =>
        change q = p at hp
        subst q
        exact ⟨rfl,(hf _ hs).2⟩
    have hi : Set.InjOn List.tail (U:Set (List Pattern)) := by
      intro i h₁ j h₂ he
      exact (hU _ h₁).1.trans ((congrArg (List.cons p) he).trans (hU _ h₂).1.symm)
    have ht := ih (D ∪ p.sites) (U.image List.tail) (by
      intro ps hs
      obtain ⟨xs,hxs,rfl⟩ := mem_image.mp hs
      exact (hU _ hxs).2)
    rw [mul_assoc]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left ht (atom_nonneg hk _))
    rw [sum_image hi,mul_sum]
    apply sum_le_sum
    intro ps hs
    exact le_of_eq (congrArg (joint κ h D) (hU _ hs).1)

end FieldParity.Local.Slabs
#print axioms FieldParity.Local.Slabs.tails
