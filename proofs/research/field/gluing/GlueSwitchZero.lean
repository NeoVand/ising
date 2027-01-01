import GlueSwitch

/-! Exact cost of passing through a chosen site. In a field the
difference from the switched product is precisely the mass in which
the second source belongs to a component touching the ghost. At zero
field these configurations have weight zero. -/
noncomputable section
namespace FieldParity.Local
open Finset IsingCover
open scoped Classical
variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] (G : Graph V E)

theorem switch_iff {x z : V} (hx : x ≠ z) (y : V) (a : Config V E) :
    (ConeMass.event G {x,z} z a ∧ y ∈ (ConeMass.recoverMark G z a).1) ↔
    (pinned G (pair y x) (pair y z) a ∧ Free G a (rep G a z)) := by
  constructor
  · exact fun h => ⟨switch_pinned G hx h.1 h.2,h.1.2.1⟩
  rintro ⟨hp,hf⟩
  have he := hp.1
  rw [split_sign hx] at he
  have hs : source ({x,z} : Finset V) = signs {x} {z} := by
    funext s
    simp [signs,source,hx]
  have hc := pair_connected G a x z (hs ▸ he) hf
  refine ⟨⟨he,hf,by simp [insert_subset_iff,hc]⟩,?_⟩
  change y ∈ block G a z
  rw [mem_block]
  by_contra hn
  have hm := hp.2 _ (valid_mark G a hf)
  rw [base_flux,pair_sign] at hm
  norm_num [mark,hn,ε] at hm

theorem switch_gap {x z : V} (hx : x ≠ z) (y : V) :
    avg G (pair y x) * avg G (pair y z) -
      ConeMass.Chart.mass G {x,z} (fun a => y ∈ a.1) =
    (∑ a : Config V E with pinned G (pair y x) (pair y z) a ∧ ¬ Free G a (rep G a z),
        mass G a) / G.Z^2 := by
  rw [ConeMass.disintegrate G (show z ∈ ({x,z} : Finset V) by simp),
    avg,avg,div_mul_div_comm,← sq,← pinned_sum,← sub_div,sum_filter,sum_filter,sum_filter,
    ← sum_sub_distrib]
  apply congrArg (· / G.Z^2)
  apply sum_congr rfl
  intro a _
  simp only [switch_iff G hx]
  by_cases hp : pinned G (pair y x) (pair y z) a <;>
    by_cases hf : Free G a (rep G a z) <;> simp [hp,hf]

theorem free_zero (hh : ∀ v, G.h v = 0) {a : Config V E} (ha : mass G a ≠ 0) (r : V) :
    Free G a r := by
  intro v _
  by_contra hv
  apply ha
  have hc : coeff G a = 0 := by
    apply prod_eq_zero (mem_univ (.inl v))
    rcases h : a (.inl v) with _|(_|_)
    · contradiction
    · simp [J,hh,c]
    · simp [J,hh,c]
  simp [mass,hc]

theorem switch_zero (hh : ∀ v, G.h v = 0) {x z : V} (hx : x ≠ z) (y : V) :
    ConeMass.Chart.mass G {x,z} (fun a => y ∈ a.1) =
      avg G (pair y x) * avg G (pair y z) := by
  symm
  rw [← sub_eq_zero,switch_gap G hx]
  refine (congrArg (· / G.Z^2) (sum_eq_zero (fun a ha => ?_))).trans (zero_div _)
  by_contra hn
  exact (mem_filter.mp ha).2.2 (free_zero G hh hn _)

end FieldParity.Local
#print axioms FieldParity.Local.switch_iff
#print axioms FieldParity.Local.switch_gap
#print axioms FieldParity.Local.free_zero
#print axioms FieldParity.Local.switch_zero

