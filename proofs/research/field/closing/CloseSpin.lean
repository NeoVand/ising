import GlueDelete
import LocalPattern
import ConeExterior

/-! Restore the field factors of isolated vertices by exchanging their
spins with independent auxiliary spins. This identifies the finite
deletion potential with the Hamiltonian deletion ratio. -/
noncomputable section
namespace FieldGlue.Close
open Finset IsingCover FieldParity.Local Real
open scoped Classical
variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable (G : Graph V E) (D : Finset V)

def mix (D : Finset V) (s t : Spin V) : Spin V :=
  fun v => if v ∈ D then t v else s v

def auxSwap (D : Finset V) : Spin V × Spin V ≃ Spin V × Spin V :=
  Equiv.mk (fun p => (mix D p.1 p.2,mix D p.2 p.1))
    (fun p => (mix D p.1 p.2,mix D p.2 p.1))
    (by intro p; ext v <;> simp [mix] <;> split <;> simp_all)
    (by intro p; ext v <;> simp [mix] <;> split <;> simp_all)

def ghost (t : Spin V) := ∏ v ∈ D, field (G.h v) (t v)

omit [DecidableEq E] in
theorem isolated (s t : Spin V) :
    ConeMass.zcut G D (mix D s t) = ConeMass.zcut G D s := by
  unfold ConeMass.zcut
  congr 1
  · apply prod_congr rfl
    intro v _
    by_cases h : v ∈ D <;> simp [ConeMass.site,mix,h]
  · apply prod_congr rfl
    intro i _
    by_cases h : G.src i ∈ D <;> by_cases h' : G.dst i ∈ D <;>
      simp [ConeMass.bond,ConeMass.masked,mix,h,h']

theorem on_factor (s : Spin V) :
    (onSet G (keep G D)).weight s = ConeMass.zcut G D s * ghost G D s := by
  have hz : ghost G D s = ∏ v, if v ∈ D then field (G.h v) (s v) else 1 := by
    rw [← prod_filter,filter_mem_eq_inter,univ_inter,ghost]
  rw [Graph.weight,ConeMass.zcut,hz,mul_right_comm _ (∏ e, ConeMass.bond _ _ _ _),
    ← prod_mul_distrib]
  congr 1
  · apply prod_congr rfl
    intro v _
    by_cases h : v ∈ D <;> simp [ConeMass.site,onSet,h]
  · apply prod_congr rfl
    intro i _
    by_cases h : G.src i ∈ D <;> by_cases h' : G.dst i ∈ D <;>
      simp [ConeMass.bond,ConeMass.masked,keep,onSet,h,h',interaction]

omit [DecidableEq E] [Fintype E] in
theorem ghost_sum :
    ∑ t, ghost G D t = (Fintype.card (Spin V):ℝ) * ∏ v ∈ D, cosh (G.h v) := by
  let f := fun v b => if v ∈ D then field (G.h v) b else 1
  have hs (t : Spin V) : ghost G D t = ∏ v, f v (t v) := by
    unfold f
    rw [← prod_filter,filter_mem_eq_inter,univ_inter,ghost]
  have hb (v : V) : (∑ b, f v b) = 2 * (if v ∈ D then cosh (G.h v) else 1) := by
    by_cases h : v ∈ D <;> simp [f,field,spin,cosh_eq,h]; ring
  simp_rw [hs]
  rw [← Fintype.prod_sum f]
  simp_rw [hb]
  rw [prod_mul_distrib,← prod_filter,filter_mem_eq_inter,univ_inter,prod_const,card_univ]
  simp [Spin]

theorem on_Z :
    (onSet G (keep G D)).Z =
    (∑ s, ConeMass.zcut G D s) * ∏ v ∈ D, cosh (G.h v) := by
  let R := Fintype.card (Spin V)
  have hp : (R:ℝ) ≠ 0 := by unfold R; positivity
  apply mul_left_cancel₀ hp
  let F := fun p : Spin V × Spin V => (onSet G (keep G D)).weight p.1
  have hm (p : Spin V × Spin V) :
      F (auxSwap D p) = ConeMass.zcut G D p.1 * ghost G D p.2 := by
    change (onSet G (keep G D)).weight (mix D p.1 p.2) = _
    rw [on_factor,isolated]
    apply congrArg (ConeMass.zcut G D p.1 * ·)
    exact prod_congr rfl (fun v hv => by simp [mix,hv])
  calc
    _ = ∑ p, F p := by simp [Fintype.sum_prod_type,F,Graph.Z,R,mul_sum]
    _ = ∑ p, F (auxSwap D p) := (Equiv.sum_comp _ F).symm
    _ = _ := by
      simp_rw [hm]
      rw [Fintype.sum_prod_type]
      simp_rw [← mul_sum,ghost_sum]
      rw [← sum_mul]
      unfold R
      ring

theorem log_tau : pot G D = log (ConeMass.tau G D) := by
  have hp : 0 < ∑ s, ConeMass.zcut G D s := by
    rw [← ConeMass.cut_eq]
    exact Graph.Z_pos _
  have hg : 0 < ∏ v ∈ D, cosh (G.h v) := prod_pos (fun _ _ => cosh_pos _)
  rw [pot,on_Z,log_mul hp.ne' hg.ne',log_prod (fun _ _ => (cosh_pos _).ne'),
    ConeMass.tau,log_div hp.ne' G.Z_pos.ne']
  ring

end FieldGlue.Close
#print axioms FieldGlue.Close.isolated
#print axioms FieldGlue.Close.on_factor
#print axioms FieldGlue.Close.ghost_sum
#print axioms FieldGlue.Close.on_Z
#print axioms FieldGlue.Close.log_tau

