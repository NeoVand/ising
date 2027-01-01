import ConeMark

/-! Route an odd bond along an arbitrary path by toggling parity.
A path may intersect itself. No choice of a spanning tree is required. -/
noncomputable section
open IsingCover FieldParity Finset
open scoped Classical
namespace ConeMass

variable {V E : Type} (G : Graph V E)

inductive Path (O : E → Prop) : V → V → Prop where
  | refl (v) : Path O v v
  | step (e) : O e → Path O (G.src e) (G.dst e)
  | symm {v w} : Path O v w → Path O w v
  | trans {u v w} : Path O u v → Path O v w → Path O u w

variable {G} {O O' : E → Prop} {u v w : V}

theorem Path.map {f : V → V} (p : Path G O v w)
    (h : ∀ e, O e → Path G O' (f (G.src e)) (f (G.dst e))) :
    Path G O' (f v) (f w) := by
  induction p with
  | refl => exact .refl _
  | step e he => exact h e he
  | symm _ hp => exact hp.symm
  | trans _ _ ha hb => exact ha.trans hb

theorem Path.mono (p : Path G O v w) (h : ∀ e, O e → O' e) : Path G O' v w :=
  p.map (f:=id) (fun e he => .step e (h e he))

def occupied (a : E → State) (e : E) := a e ≠ none

theorem graph_walk {a : E → State} (h : Path G (occupied a) v w) :
    G.Walk (fun _ => false)
      (fun e => decide (a e ≠ none)) v w false := by
  induction h with
  | refl => exact .nil _
  | step e he => exact Graph.Walk.edge (f:=fun _ => false) (ω:=fun i => decide (a i ≠ none)) e (decide_eq_true he)
  | symm _ hp => exact hp.rev
  | trans _ _ hu hv => exact hu.join hv

variable [Fintype E]
def edgeBit (G : Graph V E) (s : Spin V) (e : E) := xor (s (G.src e)) (s (G.dst e))
def phi (G : Graph V E) (a : Mask E) (s : Spin V) :=
  ∏ e, ε (a e && edgeBit G s e)
def condition (G : Graph V E) (a : E → State) (s : Spin V) :=
  ∏ e, phase (a e) (edgeBit G s e)

def Carries (G : Graph V E) (O : E → Prop) (f : Spin V → ℝ) :=
  ∃ a : Mask E, (∀ e, ¬ O e → a e = false) ∧ ∀ s, phi G a s = f s

theorem carries_one : Carries G O (fun _ => 1) :=
  ⟨fun _ => false,fun _ _ => rfl,fun _ => by simp [phi,ε]⟩

theorem Carries.mul {f g : Spin V → ℝ} (a : Carries G O f) (b : Carries G O g) :
    Carries G O (fun s => f s * g s) := by
  obtain ⟨a,ha,he⟩ := a
  obtain ⟨b,hb,hf⟩ := b
  refine ⟨fun e => xor (a e) (b e),fun e h => by simp [ha e h,hb e h],?_⟩
  intro s
  dsimp only
  rw [←he,←hf,phi,phi,phi,←prod_mul_distrib]
  refine prod_congr rfl fun e _ => ?_
  cases edgeBit G s e <;> simp [ε_xor,show ε false = 1 by rfl]

theorem Carries.prod {J : Type} {f : J → Spin V → ℝ} (I : Finset J)
    (h : ∀ j ∈ I, Carries G O (f j)) : Carries G O (fun s => ∏ j ∈ I, f j s) := by
  induction I using Finset.induction_on with
  | empty => simpa using (carries_one (G:=G) (O:=O))
  | @insert j I hj ih =>
    simp only [prod_insert hj]
    exact (h j (mem_insert_self ..)).mul (ih fun i hi => h i (mem_insert_of_mem hi))

theorem Path.route (p : Path G O v w) :
    Carries G O (fun s => ε (s v)*ε (s w)) := by
  induction p with
  | refl v =>
    have he : (fun s : Spin V => ε (s v)*ε (s v)) = fun _ => 1 := by
      funext s
      cases s v <;> simp [ε]
    rw [he]; exact carries_one
  | step e he =>
    refine ⟨fun i => decide (i=e),?_,?_⟩
    · intro i hi
      exact decide_eq_false (by rintro rfl; contradiction)
    intro s
    rw [phi,prod_eq_single e]
    · simp [edgeBit,ε_xor]
    · intro j _ hj
      simp [hj,ε]
    · simp
  | symm _ hp =>
    obtain ⟨a,ha,he⟩ := hp
    exact ⟨a,ha,fun s => (he s).trans (mul_comm _ _)⟩
  | @trans v u w _ _ hv hw =>
    obtain ⟨a,ha,he⟩ := hv.mul hw
    refine ⟨a,ha,fun s => (he s).trans ?_⟩
    have h : ε (s u)*ε (s u) = 1 := by cases s u <;> simp [ε]
    dsimp only
    rw [←mul_assoc,mul_assoc (ε (s v)),h,mul_one]

end ConeMass
#print axioms ConeMass.graph_walk
#print axioms ConeMass.Path.route
