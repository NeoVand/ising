import ConeFinish
import LocalTail

/-! The exterior partition ratio as a parity sum on the original label
sets, with zero couplings at all deleted sites and incident edges. -/
noncomputable section
open Finset IsingCover FieldParity
open scoped Classical
namespace ConeMass
variable {V E : Type} (G : Graph V E)
def cutGraph (D : Finset V) : Graph V E := { G with
  h := fun v => if v ∈ D then 0 else G.h v
  K := fun e => if masked G D e then 0 else G.K e }
def off (D : Finset V) (y : Config V E) :=
  (∀ v ∈ D, y (.inl v) = none) ∧ (∀ e, masked G D e → y (.inr e) = none)
def plug (x : Mark V E) (y : Config V E) : Config V E :=
  Sum.elim (fun v => y (.inl v)) (fun e => if masked G x.1 e then x.2 e else y (.inr e))

variable [Fintype V] [Fintype E] [DecidableEq V]
theorem cut_eq (D : Finset V) :
    (cutGraph G D).Z = ∑ s, zcut G D s := by
  rw [Graph.Z]
  apply sum_congr rfl
  intro s _
  rw [zcut,Graph.weight]
  congr 1
  · apply prod_congr rfl
    intro v _
    by_cases h : v ∈ D
    · simp [site,h,cutGraph,field]
    simp [site,h,cutGraph]
  apply prod_congr rfl
  intro e _
  by_cases h : masked G D e <;> simp [bond,cutGraph,h,interaction]

variable {G} {x : Mark V E} {y : Config V E} {M D : Finset V}

omit [DecidableEq V] in
theorem off_support (h : coeff (cutGraph G D) y ≠ 0) : off G D y := by
  have hn (i) (hi : J (cutGraph G D) i = 0) : y i = none := by
    by_contra ho
    apply h
    apply prod_eq_zero (mem_univ i)
    rw [hi]
    cases hs : y i with
    | none => contradiction
    | some b => cases b <;> simp [c]
  exact ⟨fun v hv => hn _ (by simp [J,cutGraph,hv]),fun e he => hn _ (by simp [J,cutGraph,he])⟩

theorem exterior (G : Graph V E) [DecidableEq E] (D : Finset V) :
    (cutGraph G D).Z^2 =
      ∑ y : Config V E with off G D y ∧ FieldParity.Empty G y, FieldParity.mass (cutGraph G D) y := by
  rw [partition,sum_filter]
  apply sum_congr rfl
  intro y _
  have h : FieldParity.Empty (cutGraph G D) y = FieldParity.Empty G y := rfl
  rw [h]
  by_cases he : off G D y
  · simp [he]
  have hc : coeff (cutGraph G D) y = 0 := by
    by_contra hn
    exact he (off_support hn)
  simp [FieldParity.mass,hc]

omit [DecidableEq V] in
theorem coeff_plug (hx : Valid G M x) (hy : off G x.1 y) :
    coeff G (plug G x y) = raw G x * coeff (cutGraph G x.1) y := by
  rw [coeff,coeff,Fintype.prod_sum_type,Fintype.prod_sum_type,mul_left_comm (raw G x),raw,
    ←prod_mul_distrib]
  congr 1
  · apply prod_congr rfl
    intro v _
    by_cases h : v ∈ x.1
    · simp [plug,hy.1 v h,c]
    simp [J,plug,cutGraph,h]
  apply prod_congr rfl
  intro e _
  by_cases h : masked G x.1 e
  · simp [J,plug,h,hy.2 e h,c]
  have he : x.2 e = none := by
    by_contra he
    exact h (by simp [masked,(hx.contained e he).1])
  simp [J,plug,cutGraph,h,he,c]

omit [DecidableEq V] in
theorem boundary_plug (hx : Valid G M x) (hy : off G x.1 y) (s : Spin V) :
    boundary G (plug G x y) s = source M s * boundary G y s := by
  rw [←hx.source,boundary,boundary,Fintype.prod_sum_type,Fintype.prod_sum_type,
    mul_left_comm (condition G x.2 s),condition,←prod_mul_distrib]
  apply congrArg (_ * ·)
  apply prod_congr rfl
  intro e _
  by_cases h : masked G x.1 e
  · simp [plug,h,hy.2 e h,phase,edgeBit,left,right]
  have he : x.2 e = none := by
    by_contra he
    exact h (by simp [masked,(hx.contained e he).1])
  simp [plug,h,he,phase,left,right]

end ConeMass
#print axioms ConeMass.exterior
#print axioms ConeMass.coeff_plug
#print axioms ConeMass.boundary_plug
