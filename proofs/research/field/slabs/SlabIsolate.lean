import ConeShared
import LocalDelete

/-! Slab estimates for the physical cubic lattice. -/
noncomputable section
namespace FieldParity.Local.Slabs
open IsingCover Finset Real Filter Topology
open scoped Classical
variable {κ h : ℝ}

variable {V E : Type} [DecidableEq V] [Fintype V] [Fintype E]
  {G : Graph V E} {v : V}

def isolated (G : Graph V E) (v : V) :=
  ∀ e, G.K e ≠ 0 → G.src e ≠ v ∧ G.dst e ≠ v

def erase (G : Graph V E) (D : Finset V) :=
  { G with h := fun x => if x ∈ D then 0 else G.h x }

def swapAt (v : V) : Spin V ≃ Spin V := translate (fun u => decide (u=v))

theorem isolate_swap (hi : isolated G v) (hz : G.h v = 0) (s : Spin V) :
    G.weight (swapAt v s) = G.weight s := by
  have he (w) (hw : w ≠ v) : swapAt v s w = s w := by
    simp [swapAt,translate,plus,hw]
  rw [Graph.weight,Graph.weight]
  congr 1
  · apply prod_congr rfl
    intro w _
    by_cases hw : w = v
    · simp [hw,hz,field]
    rw [he _ hw]
  apply prod_congr rfl
  intro e _
  by_cases hk : G.K e = 0
  · simp [hk,interaction]
  rw [he _ (hi e hk).1,he _ (hi e hk).2]

theorem restore (G : Graph V E) (v : V) (s : Spin V) :
    G.weight s = field (G.h v) (s v) * (erase G {v}).weight s := by
  have hv : (∏ u, if u = v then field (G.h v) (s v) else 1) = field (G.h v) (s v) := by simp
  rw [Graph.weight,Graph.weight,←hv,←mul_assoc,←prod_mul_distrib]
  apply congrArg (· * ∏ e, interaction (G.K e) (s (G.src e)) (s (G.dst e)))
  apply prod_congr rfl
  intro u _
  by_cases hu : u = v <;> simp [erase,hu,field]

theorem isolate_Z (hi : isolated G v) :
    G.Z = cosh (G.h v) * (erase G {v}).Z := by
  have hs (s : Spin V) : G.weight s + G.weight (swapAt v s) =
      2 * cosh (G.h v) * (erase G {v}).weight s := by
    rw [restore G v,restore G v (swapAt v s),isolate_swap (G:=erase G {v}) hi (by simp [erase]),
      ←add_mul]
    have he : swapAt v s v = !(s v) := by simp [swapAt,translate,plus]
    rw [he]
    apply congrArg (· * (erase G {v}).weight s)
    cases s v <;> simp [spin,field,cosh_eq] <;> ring
  have he := sum_congr (s₁:=univ) rfl (fun s _ => hs s)
  rw [sum_add_distrib,Equiv.sum_comp,←mul_sum] at he
  unfold Graph.Z
  linarith

theorem isolate_all (G : Graph V E) (D : Finset V) (hi : ∀ v ∈ D, isolated G v) :
    G.Z = (∏ v ∈ D, cosh (G.h v)) * (erase G D).Z := by
  induction D using Finset.induction_on with
  | empty => simp [erase]
  | @insert v D hv ih =>
    have h₁ := ih (fun _ h => hi _ (mem_insert_of_mem h))
    have h₂ := isolate_Z (G:=erase G D) (v:=v) (hi _ (mem_insert_self ..))
    have h : erase (erase G D) {v} = erase G (insert v D) := by
      unfold erase
      congr 1
      ext u
      simp only [mem_singleton,mem_insert]
      split_ifs <;> grind
    rw [h,show (erase G D).h v = G.h v by simp [erase,hv]] at h₂
    rw [h₁,h₂,prod_insert hv]
    ring

variable [DecidableEq E]

def removed (G : Graph V E) (D : Finset V) :=
  univ.filter fun e => G.K e ≠ 0 ∧ ConeMass.masked G D e

theorem normalize (G : Graph V E) (D : Finset V) :
    (onSet G (univ \ removed G D)).Z = (∏ v ∈ D, cosh (G.h v)) * (ConeMass.cutGraph G D).Z := by
  let H := onSet G (univ \ removed G D)
  have h (e) : H.K e = (ConeMass.cutGraph G D).K e := by
    by_cases he : G.K e = 0
    · simp [H,onSet,ConeMass.cutGraph,he]
    by_cases hd : ConeMass.masked G D e <;> simp [H,onSet,ConeMass.cutGraph,removed,he,hd]
  have hi (v) (hv : v ∈ D) : isolated H v := by
    intro e he
    rw [h] at he
    have hn : ¬ ConeMass.masked G D e := by
      intro hm
      exact he (by simp [ConeMass.cutGraph,hm])
    exact ⟨fun hy => hn (by simp [ConeMass.masked,←hy] at hv ⊢;exact .inl hv),
      fun hy => hn (by simp [ConeMass.masked,←hy] at hv ⊢;exact .inr hv)⟩
  have he : erase H D = ConeMass.cutGraph G D := by
    have hK : H.K = (ConeMass.cutGraph G D).K := funext h
    unfold erase
    rw [hK]
    unfold ConeMass.cutGraph
    congr 1
    ext v
    by_cases hv : v ∈ D <;> simp [H,onSet,hv]
  exact (isolate_all H D hi).trans (by rw [he]; rfl)

end FieldParity.Local.Slabs
#print axioms FieldParity.Local.Slabs.isolate_all
#print axioms FieldParity.Local.Slabs.normalize
