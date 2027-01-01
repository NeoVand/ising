import LocalPattern
import ConeTails

/-! A marked two-source cluster passing through a prescribed site
gives two spin insertions with that site as their common endpoint.
The pair convention handles the case when the site is itself a source. -/
noncomputable section
namespace FieldParity.Local
open Finset IsingCover
open scoped Classical

variable {V E : Type} [DecidableEq V]

theorem pair_sign (x y : V) (s : Spin V) :
    source (pair x y) s = ε (s x) * ε (s y) := by
  by_cases he : x = y
  · subst x
    cases hy : s y <;> norm_num [pair,source,ε,hy]
  · simp [pair,source,he]

theorem split_sign {x z : V} (hx : x ≠ z) (y : V) :
    signs (pair y x) (pair y z) = source {x,z} := by
  funext s
  rw [signs,pair_sign,pair_sign,source,prod_insert (by simpa using hx),prod_singleton]
  cases s y <;> simp only [show ε false = 1 from rfl,show ε true = -1 from rfl] <;> ring

variable [Fintype V] [Fintype E] (G : Graph V E)

theorem switch_pinned {x z y : V} (hx : x ≠ z) {a : Config V E}
    (he : ConeMass.event G {x,z} z a) (hy : y ∈ block G a z) :
    pinned G (pair y x) (pair y z) a := by
  constructor
  · rw [split_sign hx]
    exact he.1
  · intro t ht
    have ht' : t y = t z := by
      rw [← constant_label G a ht y, (mem_block G a z y).mp hy,constant_label G a ht z]
    rw [base_flux,pair_sign,ht']
    cases t z <;> norm_num [ε]

theorem switch_product (hk : ∀ e, 0 ≤ G.K e) (hh : ∀ v, 0 ≤ G.h v)
    {x z : V} (hx : x ≠ z) (y : V) :
    ConeMass.Chart.mass G {x,z} (fun a => y ∈ a.1) ≤
      avg G (pair y x) * avg G (pair y z) := by
  rw [ConeMass.disintegrate G (show z ∈ ({x,z} : Finset V) by simp),
    avg,avg,div_mul_div_comm,← sq,← pinned_sum]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun a _ _ => mass_nonneg G hk hh a)
  intro a ha
  simp only [mem_filter] at ha
  obtain ⟨_,he,hy⟩ := ha
  exact mem_filter.mpr ⟨mem_univ _,switch_pinned G hx he hy⟩

theorem switch_bound (hk : ∀ e, 0 ≤ G.K e) (hh : ∀ v, 0 ≤ G.h v)
    {x z : V} (hx : x ≠ z) (y : V) :
    ConeMass.Chart.mass G {x,z} (fun a => y ∈ a.1) ≤ avg G (pair y z) := by
  refine (switch_product G hk hh hx y).trans (mul_le_of_le_one_left (gks₁ G hk hh _) ?_)
  exact (div_le_one G.Z_pos).mpr ((le_abs_self _).trans (sum_bound G _))

end FieldParity.Local
#print axioms FieldParity.Local.pair_sign
#print axioms FieldParity.Local.split_sign
#print axioms FieldParity.Local.switch_pinned
#print axioms FieldParity.Local.switch_product
#print axioms FieldParity.Local.switch_bound

