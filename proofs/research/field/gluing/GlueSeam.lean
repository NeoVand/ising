import GlueLocal

/-! Moving a transverse test past one letter changes its mask by an
explicit coboundary, so conservation makes the flux independent of i. -/
noncomputable section
namespace FieldGlue
open Finset FieldParity
open scoped Classical
variable {M : ℕ} [NeZero M] {X E : Fin M → Type}
variable (G : Cycle X E) (a : Charge (ArcE E))

def seam (i : Fin M) : ArcE E → Bool :=
  fun e => decide (e.1 = i) && gradient (G e.1) (exit _) e.2

def cell (i : Fin M) : Node X → Bool := fun z => decide (z.1 = i)

theorem cross (i : Fin M) (e : ArcE E) :
    xor (seam G i e) (seam G (i+1) e) = gradient (glue G) (cell (i+1)) e := by
  rcases e with ⟨j,e⟩
  have hv (u : Piece (X j)) : cell (i+1) (point j u) =
      if exit _ u then decide (j = i) else decide (j = i+1) := by
    cases u <;> simp [cell,point,exit]; rfl
  simp only [seam,gradient,glue,hv]
  cases exit _ ((G j).src e) <;> cases exit _ ((G j).dst e) <;>
    cases decide (j = i) <;> cases decide (j = i+1) <;> rfl

variable [∀ j, Fintype (E j)]

omit [NeZero M] in
theorem seam_bd (i : Fin M) :
    sign a (seam G i) = bd (G i) (charges a i) (exit _) := by
  unfold sign
  rw [Fintype.prod_sigma,prod_eq_single_of_mem i (mem_univ _)]
  · simp [bd,sign,seam,charges]
  · intro j _ hj
    simp [seam,hj,phase,ε]

theorem conserved (hc : sourceless (glue G) a) (i j : Fin M) :
    sign a (seam G i) = sign a (seam G j) := by
  refine around (fun k => sign a (seam G k)) ?_ i j
  intro k
  have h := hc (cell (k+1))
  have he : gradient (glue G) (cell (k+1)) =
      fun e => xor (seam G k e) (seam G (k+1) e) := funext fun e => (cross G k e).symm
  rw [bd,he,sign_xor] at h
  rw [← mul_one (sign a (seam G k)),← sign_sq a (seam G (k+1)),← mul_assoc,h,one_mul]

/-- A winding-one identification of masks can be certified by giving
a Boolean chart on the vertices and checking it on each bond. -/
def Winding (G : Cycle X E) (f : ArcE E → Bool) : Prop :=
  ∃ (i : Fin M) (x : Node X → Bool), ∀ e,
    f e = xor (seam G i e) (gradient (glue G) x e)

variable {G a} {f : ArcE E → Bool}
theorem Winding.at_joint (hf : Winding G f) (hc : sourceless (glue G) a) (i : Fin M) :
    sign a f = bd (G i) (charges a i) (exit _) := by
  obtain ⟨j,x,h⟩ := hf
  rw [funext h,gauge hc,conserved G a hc j i,seam_bd]

theorem ring_iff (hf : Winding G f) :
    ringState (glue G) a f ↔
    ∀ i, openState (G i) (charges a i) (start _) (stop _) := by
  constructor
  · rintro ⟨he,ho,hc⟩ i
    have h := odd_local (i := i) he ((hf.at_joint he i).symm.trans (sign_odd a f ho))
    exact ⟨h, connected_local hc h⟩
  · intro h
    have he := even_glue G a (fun i => (h i).1)
    refine ⟨he,?_,connects_glue G a (fun i => (h i).2)⟩
    rw [hf.at_joint he 0,(h 0).1]
    norm_num [exit,start,stop,ε]

end FieldGlue
#print axioms FieldGlue.cross
#print axioms FieldGlue.seam_bd
#print axioms FieldGlue.conserved
#print axioms FieldGlue.Winding.at_joint
#print axioms FieldGlue.ring_iff

