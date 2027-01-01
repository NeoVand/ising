import GlueSwitchZero

/-! The switched product controls occupancy of a whole set. Hitting
the set on an event suffices to bound the mass of that event. -/
noncomputable section
namespace FieldParity.Local
open Finset IsingCover
open scoped Classical
variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] (G : Graph V E)

theorem visit_sum (A S : Finset V) :
    (∑ a : ConeMass.Mark V E with ConeMass.Valid G A a,
       ((S ∩ a.1).card:ℝ) * ConeMass.weight G a) =
    ∑ y ∈ S, ConeMass.Chart.mass G A (fun a => y ∈ a.1) := by
  simp only [ConeMass.Chart.mass,sum_filter]
  rw [sum_comm (s:=S)]
  apply sum_congr rfl
  intro a _
  by_cases ha : ConeMass.Valid G A a
  · simp only [ha,ite_true,true_and]
    rw [← sum_filter,filter_mem_eq_inter,sum_const,nsmul_eq_mul]
  · simp [ha]

theorem visit_zero (hh : ∀ v, G.h v = 0) {x z : V} (hx : x ≠ z) (S : Finset V) :
    (∑ a : ConeMass.Mark V E with ConeMass.Valid G {x,z} a,
       ((S ∩ a.1).card:ℝ) * ConeMass.weight G a) =
    ∑ y ∈ S, avg G (pair y x) * avg G (pair y z) := by
  rw [visit_sum]
  exact sum_congr rfl (fun _ _ => switch_zero G hh hx _)

theorem switch_hit (hk : ∀ e, 0 ≤ G.K e) (hh : ∀ v, 0 ≤ G.h v)
    {x z : V} (hx : x ≠ z) (S : Finset V) (P : ConeMass.Mark V E → Prop)
    (hit : ∀ a, ConeMass.Valid G {x,z} a → P a → ∃ y ∈ S, y ∈ a.1) :
    ConeMass.Chart.mass G {x,z} P ≤
      ∑ y ∈ S, avg G (pair y x) * avg G (pair y z) := by
  refine le_trans ?_ (sum_le_sum (s:=S) (fun y _ => switch_product G hk hh hx y))
  rw [← visit_sum]
  unfold ConeMass.Chart.mass
  rw [sum_filter,sum_filter]
  apply sum_le_sum
  intro a _
  by_cases hv : ConeMass.Valid G {x,z} a
  · by_cases hp : P a
    · obtain ⟨y,hy,hu⟩ := hit a hv hp
      have hn : 1 ≤ (S ∩ a.1).card := card_pos.mpr ⟨y,mem_inter.mpr ⟨hy,hu⟩⟩
      simp only [hv,hp,and_true,ite_true]
      exact le_mul_of_one_le_left (ConeMass.weight_nonneg G hk a) (by exact_mod_cast hn)
    · simp only [hv,hp,and_false,ite_false,ite_true]
      exact mul_nonneg (Nat.cast_nonneg _) (ConeMass.weight_nonneg G hk a)
  · simp [hv]

end FieldParity.Local
#print axioms FieldParity.Local.visit_sum
#print axioms FieldParity.Local.visit_zero
#print axioms FieldParity.Local.switch_hit

