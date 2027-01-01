import ZeroSwitch
noncomputable section
namespace FieldParity.Local.Zero
open Finset IsingCover Real Filter Topology IsingWind.Flat
open scoped Classical
variable {V E : Type} [DecidableEq V]

variable [Fintype V] [Fintype E] (G : Graph V E)
variable {T : Finset V} {x y : V}

theorem partner (hh : ∀ v, G.h v = 0) {a : Config V E} (hm : mass G a ≠ 0)
    (hp : pinned G ∅ T a) (hx : x ∈ T) :
    ∃ y ∈ T.erase x, y ∈ block G a x := by
  by_contra! hn
  let t := mark G a (rep G a x)
  have ht := hp.2 t (valid_mark G a (free_zero G hh hm _))
  have he : source T t = -1 := by
    unfold source
    rw [prod_eq_single_of_mem x hx]
    · simp [t,mark,ε]
    intro i hi hn'
    have hu := hn i (mem_erase.mpr ⟨hn',hi⟩)
    simp only [mem_block] at hu
    simp [t,mark,hu,ε]
  rw [base_flux,he] at ht
  norm_num at ht

omit [Fintype V] in
theorem peel (hx : x ∈ T) (hy : y ∈ T.erase x) :
    signs ((T.erase x).erase y) (pair x y) = signs ∅ T := by
  funext s
  have h : source T s = ε (s x) * source (T.erase x) s :=
    (mul_prod_erase _ _ hx).symm
  have h' : source (T.erase x) s = ε (s y) * source ((T.erase x).erase y) s :=
    (mul_prod_erase _ _ hy).symm
  rw [signs,signs,pair_sign,h,h',show source (∅:Finset V) s = 1 by simp [source]]
  ring

theorem union_charge {I : Type} (hk : ∀ e, 0 ≤ G.K e) (hh : ∀ v, 0 ≤ G.h v)
    (U : Finset I) (P : Config V E → Prop) (Q : I → Config V E → Prop)
    (hc : ∀ a, mass G a ≠ 0 → P a → ∃ i ∈ U, Q i a) :
    (∑ a ∈ univ.filter P, mass G a) / G.Z^2 ≤
      ∑ i ∈ U, (∑ a ∈ univ.filter (Q i), mass G a) / G.Z^2 := by
  rw [← sum_div]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  simp only [sum_filter]
  rw [sum_comm (s:=U)]
  apply sum_le_sum
  intro a _
  have hn (i : I) (_ : i ∈ U) : 0 ≤ if Q i a then mass G a else 0 :=
    ite_nonneg (mass_nonneg G hk hh a) le_rfl
  by_cases hm : mass G a = 0
  · simp [hm]
  split
  · rename_i ha
    obtain ⟨i,hi,hu⟩ := hc a hm ha
    simpa only [hu,ite_true] using single_le_sum hn hi
  exact sum_nonneg hn

theorem wick (hk : ∀ e, 0 ≤ G.K e) (hh : ∀ v, G.h v = 0) (hx : x ∈ T) :
    avg G T ≤ ∑ y ∈ T.erase x, avg G ((T.erase x).erase y) * avg G (pair x y) := by
  let Q := fun y => pinned G ((T.erase x).erase y) (pair x y)
  have hc (a : Config V E) (hm : mass G a ≠ 0) (ha : pinned G ∅ T a) :
      ∃ y ∈ T.erase x, Q y a := by
    obtain ⟨y,hy,hb⟩ := partner G hh hm ha hx
    have hn : x ≠ y := (mem_erase.mp hy).1.symm
    refine ⟨y,hy,(peel hx hy).symm ▸ ha.1,collective G ?_ (x:=x) ?_⟩
    · simp [pair,hn]
    rw [pair,ite_eq_right hn]
    exact insert_subset (by simp) (singleton_subset_iff.mpr hb)
  have hu := union_charge G hk (fun v => (hh v).ge) (T.erase x) _ Q hc
  simp only [Q,pinned_sum,show spinSum G ∅ = G.Z by simp [spinSum,monomial,Graph.Z]] at hu
  rw [show G.Z * spinSum G T / G.Z^2 = avg G T by
    have := G.Z_pos
    rw [avg]
    field_simp] at hu
  simpa only [avg,div_mul_div_comm,← sq] using hu

end FieldParity.Local.Zero
#print axioms FieldParity.Local.Zero.partner
#print axioms FieldParity.Local.Zero.peel
#print axioms FieldParity.Local.Zero.union_charge
#print axioms FieldParity.Local.Zero.wick
