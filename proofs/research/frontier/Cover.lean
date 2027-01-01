import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Combinatorics.SetFamily.FourFunctions
import Mathlib.GroupTheory.QuotientGroup.Defs
import Mathlib.Tactic.Abel

/-!
# Two-replica cover identity on a finite Ising multigraph

Each oriented edge label represents one undirected bond. Endpoint maps may have
loops and parallel edges. A Boolean function on the edge labels prescribes the
interchanges of the two sheets. The proof expands each cover edge into its
closed and open disagreement terms, then reindexes the spin sum by a
vertex-wise choice of sheet. The sign condition is proved equivalent to
absence of an occupied closed walk of odd signature.
-/

noncomputable section
namespace IsingCover

structure Graph (V E : Type*) where
  src : E → V
  dst : E → V
  K : E → ℝ
  h : V → ℝ

abbrev Spin (V : Type*) := V → Bool
abbrev Pair (V : Type*) := Spin V × Spin V
abbrev Mask (E : Type*) := E → Bool

/-- True is a plus spin. -/
def spin (s : Bool) : ℝ := if s then 1 else -1

def field (h : ℝ) (x : Bool) := Real.exp (h * spin x)
def interaction (K : ℝ) (x y : Bool) := Real.exp (K * spin x * spin y)

def first (f x y : Bool) : Bool := if f then y else x

/-- A doubled edge with the target spins exchanged when f is true. -/
def edge (K : ℝ) (f x y z w : Bool) : ℝ :=
  interaction K x (first f z w) * interaction K y (first f w z)

/-- Both ends must be disagreement sites. The first spins agree along
the (possibly twisted) sheet. -/
def eligible (f x y z w : Bool) : Prop :=
  x ≠ y ∧ z ≠ w ∧ x = first f z w

instance (f x y z w : Bool) : Decidable (eligible f x y z w) := by
  unfold eligible
  infer_instance

def openProb (K : ℝ) (f x y z w : Bool) : ℝ :=
  if eligible f x y z w then 1 - Real.exp (-4*K) else 0

def bond (K : ℝ) (f x y z w b : Bool) : ℝ :=
  let p := openProb K f x y z w
  if b then p else 1-p

def marked (K : ℝ) (f x y z w b : Bool) : ℝ :=
  edge K f x y z w * bond K f x y z w b

theorem bond_sum (K : ℝ) (f x y z w : Bool) :
    ∑ b, bond K f x y z w b = 1 := by
  rw [Fintype.sum_bool]
  simp [bond]

theorem bond_nonneg {K : ℝ} (hK : 0 ≤ K) (f x y z w b : Bool) :
    0 ≤ bond K f x y z w b := by
  have hl := (Real.exp_le_one_iff).mpr (show -4*K ≤ 0 by linarith)
  have hg := Real.exp_pos (-4*K)
  unfold bond openProb
  dsimp
  split_ifs <;> linarith

theorem closed_positive (K : ℝ) (f x y z w : Bool) :
    0 < bond K f x y z w false := by
  simp only [bond, openProb, Bool.false_eq_true, ↓reduceIte]
  split <;> simp [Real.exp_pos]

theorem open_positive {K : ℝ} (hK : 0 < K) {f x y z w : Bool}
    (he : eligible f x y z w) : 0 < bond K f x y z w true := by
  simp [bond,openProb,he,Real.exp_lt_one_iff]
  all_goals linarith

/-- The weight of a closed edge is insensitive to the prescribed twist.
If both ends disagree, it reduces to exp(-2K) for either relative sign. -/
theorem closed_same (K : ℝ) (f x y z w : Bool) :
    marked K f x y z w false = marked K false x y z w false := by
  have he : Real.exp (-K) * Real.exp (-K) =
      Real.exp K * Real.exp K * Real.exp (-4*K) := by
    simp only [← Real.exp_add]
    congr 1
    ring
  cases f <;> cases x <;> cases y <;> cases z <;> cases w <;>
    simp [marked,edge,bond,openProb,eligible,first,interaction,spin,he,mul_comm]

theorem occupied_cut {K : ℝ} {f x y z w : Bool}
    (hn : marked K f x y z w true ≠ 0) : xor x z = f := by
  by_cases he : eligible f x y z w
  · rcases he with ⟨_,h,hs⟩
    subst x
    cases f <;> cases z <;> cases w <;> simp_all [first]
  · simp [marked,bond,openProb,he] at hn

set_option maxHeartbeats 500000 in
/-- Changing the sheet at one or both ends reassigns the twist. -/
theorem gauge_edge (K : ℝ) (a c x y z w b : Bool) :
    marked K (xor a c) x y z w b =
      marked K false (first a x y) (first a y x) (first c z w) (first c w z) b := by
  cases a <;> cases c <;> cases x <;> cases y <;> cases z <;> cases w <;>
    simp [marked,edge,bond,openProb,eligible,first,mul_comm]

theorem switch_edge (K : ℝ) (f a c x y z w b : Bool)
    (hc : b = true → xor a c = f) :
    marked K f x y z w b =
      marked K false (first a x y) (first a y x) (first c z w) (first c w z) b := by
  rw [← gauge_edge]
  cases b
  · rw [closed_same, closed_same K (xor a c)]
  · rw [hc rfl]

def switch (g : Spin V) (s : Pair V) : Pair V :=
  (fun v => first (g v) (s.1 v) (s.2 v), fun v => first (g v) (s.2 v) (s.1 v))

theorem switch_twice (g : Spin V) : Function.Involutive (switch g) := by
  intro s
  ext v <;> cases h : g v <;> simp [switch,first,h]

def switchEquiv (g : Spin V) : Pair V ≃ Pair V :=
  ⟨switch g, switch g, switch_twice g, switch_twice g⟩

namespace Graph
variable {V E : Type*} (G : Graph V E)

/-- A finite occupied walk, carrying its mod-two signature. -/
inductive Walk (f ω : Mask E) : V → V → Bool → Prop where
  | nil (u : V) : Walk f ω u u false
  | edge (e : E) (h : ω e = true) : Walk f ω (G.src e) (G.dst e) (f e)
  | rev {u v : V} {b : Bool} : Walk f ω u v b → Walk f ω v u b
  | join {u v w : V} {a b : Bool} :
      Walk f ω u v a → Walk f ω v w b → Walk f ω u w (xor a b)

def Odd (f ω : Mask E) : Prop := ∃ u, G.Walk f ω u u true
def Cut (f ω : Mask E) (g : Spin V) : Prop :=
  ∀ e, ω e = true → xor (g (G.src e)) (g (G.dst e)) = f e

variable {G} {f ω : Mask E} {u v w : V} {a b : Bool}

theorem Walk.cut_value (p : G.Walk f ω u v b) {g : Spin V} (hg : G.Cut f ω g) :
    xor (g u) (g v) = b := by
  induction p with
  | nil => simp
  | edge e h => exact hg e h
  | rev _ hi => rw [Bool.xor_comm,hi]
  | @join x y z r s _ _ hr hs =>
    rw [← hr,← hs]
    cases g x <;> cases g y <;> cases g z <;> rfl

theorem Cut.no_odd {g : Spin V} (hg : G.Cut f ω g) : ¬ G.Odd f ω := by
  rintro ⟨u,h⟩
  simpa using h.cut_value hg

theorem Walk.unique (p : G.Walk f ω u v a) (q : G.Walk f ω u v b)
    (h : ¬ G.Odd f ω) : a=b := by
  by_contra hne
  have hv : xor a b = true := by cases a <;> cases b <;> simp_all
  exact h ⟨u, hv ▸ p.join q.rev⟩

/-- Pick a root that depends only on the connected component. -/
def root (G : Graph V E) (f ω : Mask E) (v : V) : V :=
  Classical.choose (show ∃ u, ∃ b, G.Walk f ω u v b from ⟨v,false,.nil v⟩)

theorem root_path (G : Graph V E) (f ω : Mask E) (v : V) :
    ∃ b, G.Walk f ω (G.root f ω v) v b :=
  Classical.choose_spec (show ∃ u, ∃ b, G.Walk f ω u v b from ⟨v,false,.nil v⟩)

theorem Walk.same_root (p : G.Walk f ω u v b) :
    G.root f ω u = G.root f ω v := by
  have he : (fun x => ∃ r, G.Walk f ω x u r) = (fun x => ∃ r, G.Walk f ω x v r) := by
    funext x
    apply propext
    constructor
    · rintro ⟨r,t⟩
      exact ⟨_,t.join p⟩
    · rintro ⟨r,t⟩
      exact ⟨_,t.join p.rev⟩
  unfold root
  congr 1

theorem cut_of_no_odd (h : ¬ G.Odd f ω) : ∃ g, G.Cut f ω g := by
  let g := fun x => Classical.choose (G.root_path f ω x)
  have hg (x : V) : G.Walk f ω (G.root f ω x) x (g x) :=
    Classical.choose_spec (G.root_path f ω x)
  refine ⟨g, ?_⟩
  intro e he
  have t := Walk.edge (G:=G) (f:=f) e he
  have hu := hg (G.src e)
  rw [t.same_root] at hu
  exact (hu.rev.join (hg (G.dst e))).unique t h

theorem no_odd_iff_cut : ¬ G.Odd f ω ↔ ∃ g, G.Cut f ω g :=
  ⟨cut_of_no_odd,fun ⟨_,hg⟩ => hg.no_odd⟩

variable (G) [Fintype V] [Fintype E]

def weight (s : Spin V) :=
  (∏ v, field (G.h v) (s v)) *
  (∏ e, interaction (G.K e) (s (G.src e)) (s (G.dst e)))

/-- Check the ordinary Hamiltonian including all field terms. -/
theorem weight_exp (s : Spin V) :
    G.weight s = Real.exp ((∑ v, G.h v * spin (s v)) +
         ∑ e, G.K e * spin (s (G.src e)) * spin (s (G.dst e))) := by
  rw [Real.exp_add, Real.exp_sum, Real.exp_sum]
  rfl

def pairFields (s : Pair V) :=
  ∏ v, field (G.h v) (s.1 v) * field (G.h v) (s.2 v)

def coverWeight (f : Mask E) (s : Pair V) :=
  G.pairFields s * ∏ e, edge (G.K e) (f e)
    (s.1 (G.src e)) (s.2 (G.src e)) (s.1 (G.dst e)) (s.2 (G.dst e))

def untwisted (E : Type*) : Mask E := fun _ => false

theorem ordinary_pair (s : Pair V) :
    G.coverWeight (untwisted E) s = G.weight s.1 * G.weight s.2 := by
  simp only [coverWeight, pairFields, weight, edge, untwisted, first, Bool.false_eq_true,
    ↓reduceIte, Finset.prod_mul_distrib]
  ring

def kernel (f : Mask E) (s : Pair V) (ω : Mask E) :=
  ∏ e, bond (G.K e) (f e)
    (s.1 (G.src e)) (s.2 (G.src e)) (s.1 (G.dst e)) (s.2 (G.dst e)) (ω e)

def term (f : Mask E) (s : Pair V) (ω : Mask E) :=
  G.pairFields s * ∏ e, marked (G.K e) (f e)
    (s.1 (G.src e)) (s.2 (G.src e)) (s.1 (G.dst e)) (s.2 (G.dst e)) (ω e)

theorem term_eq (f : Mask E) (s : Pair V) (ω : Mask E) :
    G.term f s ω = G.coverWeight f s * G.kernel f s ω := by
  simp only [term, marked, coverWeight, kernel, Finset.prod_mul_distrib, mul_assoc]

omit [Fintype E] in
theorem pairFields_switch (g : Spin V) (s : Pair V) :
    G.pairFields (switch g s) = G.pairFields s := by
  apply Finset.prod_congr rfl
  intro i _
  cases hi : g i <;> simp [switch,first,hi,mul_comm]

theorem term_switch (s : Pair V) {g : Spin V} (hc : G.Cut f ω g) :
    G.term f s ω = G.term (untwisted E) (switch g s) ω := by
  unfold term
  rw [G.pairFields_switch]
  congr 1
  apply Finset.prod_congr rfl
  intro e _
  exact switch_edge _ _ _ _ _ _ _ _ _ (hc e)

theorem term_zero (s : Pair V) (ho : G.Odd f ω) :
    G.term f s ω = 0 := by
  by_contra hn
  refine Cut.no_odd (g:=s.1) ?_ ho
  intro e he
  apply occupied_cut (K:=G.K e) (y:=s.2 (G.src e)) (w:=s.2 (G.dst e))
  intro hz
  apply hn
  unfold term
  apply mul_eq_zero_of_right
  apply Finset.prod_eq_zero (Finset.mem_univ e)
  rw [he]
  exact hz

theorem weight_pos (s : Spin V) : 0 < G.weight s := by
  rw [G.weight_exp]
  exact Real.exp_pos _

theorem coverWeight_pos (f : Mask E) (s : Pair V) : 0 < G.coverWeight f s := by
  apply mul_pos
  · apply Finset.prod_pos
    intro i _
    exact mul_pos (Real.exp_pos _) (Real.exp_pos _)
  · apply Finset.prod_pos
    intro i _
    exact mul_pos (Real.exp_pos _) (Real.exp_pos _)

omit [Fintype V] in
theorem kernel_nonneg (hK : ∀ e, 0 ≤ G.K e) (f : Mask E) (s : Pair V) (ω : Mask E) :
    0 ≤ G.kernel f s ω := by
  apply Finset.prod_nonneg
  intro e _
  exact bond_nonneg (hK e) _ _ _ _ _ _

theorem term_nonneg (hK : ∀ e, 0 ≤ G.K e) (f : Mask E) (s : Pair V) (ω : Mask E) :
    0 ≤ G.term f s ω := by
  rw [term_eq]
  exact mul_nonneg (G.coverWeight_pos f s).le (G.kernel_nonneg hK f s ω)

variable [DecidableEq V] [DecidableEq E]

def Z := ∑ s : Spin V, G.weight s

def coverZ (f : Mask E) := ∑ s : Pair V, G.coverWeight f s

omit [DecidableEq E] in
theorem Z_pos : 0 < G.Z :=
  Finset.sum_pos (fun s _ => G.weight_pos s) Finset.univ_nonempty

omit [DecidableEq E] in
theorem coverZ_pos (f : Mask E) : 0 < G.coverZ f :=
  Finset.sum_pos (fun s _ => G.coverWeight_pos f s) Finset.univ_nonempty

omit [DecidableEq E] in
theorem coverZ_base : G.coverZ (untwisted E) = G.Z^2 := by
  unfold coverZ Z
  simp_rw [ordinary_pair]
  rw [sq, Fintype.sum_mul_sum, Fintype.sum_prod_type]

omit [Fintype V] [DecidableEq V] in
theorem kernel_sum (f : Mask E) (s : Pair V) :
    ∑ ω : Mask E, G.kernel f s ω = 1 := by
  let k := fun e b => bond (G.K e) (f e)
    (s.1 (G.src e)) (s.2 (G.src e)) (s.1 (G.dst e)) (s.2 (G.dst e)) b
  change ∑ ω : E → Bool, ∏ e, k e (ω e) = 1
  rw [← Fintype.prod_sum (κ:=fun _ : E => Bool) k]
  apply Finset.prod_eq_one
  intro e _
  exact bond_sum _ _ _ _ _ _

omit [DecidableEq V] in
theorem sum_term (f : Mask E) (s : Pair V) :
    ∑ ω, G.term f s ω = G.coverWeight f s := by
  simp_rw [term_eq]
  rw [← Finset.mul_sum, kernel_sum, mul_one]

theorem expand (f : Mask E) :
    G.coverZ f = ∑ ω, ∑ s, G.term f s ω := by
  rw [Finset.sum_comm]
  simp_rw [sum_term]
  rfl

/-- Unnormalized marginal on the bonds for independent replicas. -/
def mass (ω : Mask E) := ∑ s, G.term (untwisted E) s ω

omit [DecidableEq E] in
theorem mass_formula (ω : Mask E) : G.mass ω =
    ∑ s : Spin V, ∑ t : Spin V, G.weight s * G.weight t *
      G.kernel (untwisted E) (s,t) ω := by
  unfold mass
  rw [Fintype.sum_prod_type]
  simp_rw [term_eq,ordinary_pair]

theorem sum_mass : ∑ ω, G.mass ω = G.Z^2 := by
  unfold mass
  rw [← expand, coverZ_base]

omit [DecidableEq E] in
theorem mass_nonneg (hK : ∀ e, 0 ≤ G.K e) (ω : Mask E) : 0 ≤ G.mass ω :=
  Finset.sum_nonneg fun s _ => G.term_nonneg hK _ s ω

open scoped Classical

omit [DecidableEq E] in
/-- At fixed bonds, an odd walk annihilates the twisted sum. Otherwise
the spin sum is a permutation of the untwisted sum. -/
theorem sector (f ω : Mask E) :
    ∑ s, G.term f s ω = if G.Odd f ω then 0 else G.mass ω := by
  by_cases ho : G.Odd f ω
  · rw [ite_eq_left ho]
    exact Finset.sum_eq_zero fun s _ => G.term_zero s ho
  rw [ite_eq_right ho]
  obtain ⟨g,hg⟩ := cut_of_no_odd ho
  exact Fintype.sum_equiv (switchEquiv g) _ _ fun s => G.term_switch s hg

/-- The marginal probability of a bond event. For signed couplings this
is a normalized, potentially signed, weight. Positivity uses K ≥ 0. -/
def prob (A : Mask E → Prop) : ℝ :=
  (∑ ω, if A ω then G.mass ω else 0) / G.Z^2

theorem prob_nonneg (hK : ∀ e, 0 ≤ G.K e) (A : Mask E → Prop) :
    0 ≤ G.prob A := by
  apply div_nonneg _ (sq_nonneg _)
  apply Finset.sum_nonneg
  intro ω _
  split
  · exact G.mass_nonneg hK ω
  · exact le_rfl

theorem prob_mono (hK : ∀ e, 0 ≤ G.K e) {A B : Mask E → Prop}
    (h : ∀ ω, A ω → B ω) : G.prob A ≤ G.prob B := by
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  apply Finset.sum_le_sum
  intro ω _
  by_cases ha : A ω
  · simp [ha,h _ ha]
  · simp only [ite_eq_right ha]
    split
    · exact G.mass_nonneg hK ω
    · exact le_rfl

theorem prob_univ : G.prob (fun _ => True) = 1 := by
  simp [prob, sum_mass, pow_ne_zero 2 G.Z_pos.ne']

theorem prob_le_one (hK : ∀ e, 0 ≤ G.K e) (A : Mask E → Prop) :
    G.prob A ≤ 1 :=
  (G.prob_mono hK (A:=A) (B:=fun _ => True) fun _ _ => trivial).trans_eq G.prob_univ

theorem complement (A : Mask E → Prop) :
    G.prob (fun ω => ¬ A ω) = 1 - G.prob A := by
  rw [eq_sub_iff_add_eq]
  unfold prob
  rw [← add_div, ← Finset.sum_add_distrib]
  rw [div_eq_iff (pow_ne_zero 2 G.Z_pos.ne'),one_mul,← G.sum_mass]
  apply Fintype.sum_congr
  intro ω
  by_cases h : A ω <;> simp [h]

theorem cover_probability (f : Mask E) :
    G.coverZ f / G.Z^2 = 1 - G.prob (G.Odd f) := by
  rw [G.expand, ← G.complement]
  unfold prob
  congr 1
  apply Fintype.sum_congr
  intro ω
  rw [sector]
  by_cases h : G.Odd f ω <;> simp [h]

theorem odd_lt_one (f : Mask E) : G.prob (G.Odd f) < 1 :=
  sub_pos.mp (by rw [← cover_probability]; exact div_pos (G.coverZ_pos f) (pow_pos G.Z_pos 2))

theorem cover_le_square (hK : ∀ e, 0 ≤ G.K e) (f : Mask E) :
    G.coverZ f ≤ G.Z^2 := by
  apply (div_le_one (pow_pos G.Z_pos 2)).mp
  rw [G.cover_probability]
  exact sub_le_self _ (G.prob_nonneg hK _)

/-- The two-sheet graph itself. Each lifted edge retains the base coupling. -/
def lift (f : Mask E) : Graph (V × Bool) (E × Bool) where
  src t := (G.src t.1, t.2)
  dst t := (G.dst t.1, xor t.2 (f t.1))
  K t := G.K t.1
  h t := G.h t.1

def splitSpin (V : Type*) : Spin (V × Bool) ≃ Pair V where
  toFun s := (fun v => s (v,false),fun v => s (v,true))
  invFun s t := if t.2 then s.2 t.1 else s.1 t.1
  left_inv s := by funext ⟨v,b⟩; cases b <;> rfl
  right_inv _ := rfl

omit [DecidableEq V] [DecidableEq E] in
theorem lifted_weight (f : Mask E) (s : Spin (V × Bool)) :
    (G.lift f).weight s = G.coverWeight f (splitSpin V s) := by
  unfold weight coverWeight pairFields
  rw [Fintype.prod_prod_type, Fintype.prod_prod_type]
  congr 1
  · apply Fintype.prod_congr
    intro v
    rw [Fintype.prod_bool]
    exact mul_comm _ _
  · apply Fintype.prod_congr
    intro e
    rw [Fintype.prod_bool]
    cases he : f e <;> simp [lift,he,edge,first,splitSpin,mul_comm]

omit [DecidableEq E] in
theorem lifted_Z (f : Mask E) : (G.lift f).Z = G.coverZ f :=
  Fintype.sum_equiv (splitSpin V) _ _ (G.lifted_weight f)

theorem identity (f : Mask E) :
    (G.lift f).Z / G.Z^2 = 1 - G.prob (G.Odd f) := by
  rw [lifted_Z,cover_probability]

def pressure := Real.log G.Z / Fintype.card V

theorem pressure_drop [Nonempty V] (f : Mask E) :
    G.pressure - (G.lift f).pressure =
      -Real.log (1-G.prob (G.Odd f)) / (2*(Fintype.card V : ℝ)) := by
  rw [← G.identity, Real.log_div (G.lift f).Z_pos.ne' (pow_ne_zero 2 G.Z_pos.ne'),
      Real.log_pow]
  unfold pressure
  rw [Fintype.card_prod,Fintype.card_bool]
  push_cast
  ring

theorem pressure_mono [Nonempty V] (hK : ∀ e, 0 ≤ G.K e) (f : Mask E) :
    (G.lift f).pressure ≤ G.pressure := by
  apply sub_nonneg.mp
  rw [pressure_drop]
  have h := G.prob_nonneg hK (G.Odd f)
  exact div_nonneg (neg_nonneg.mpr <| Real.log_nonpos (by linarith [G.odd_lt_one f])
    (by linarith)) (by positivity)

omit [DecidableEq E] in
theorem mass_pos (hK : ∀ e, 0 < G.K e) (ω : Mask E) : 0 < G.mass ω := by
  apply Finset.sum_pos' (fun s _ => G.term_nonneg (fun e => (hK e).le) _ s ω)
  let s : Pair V := (fun _ => true,fun _ => false)
  refine ⟨s,Finset.mem_univ _,?_⟩
  rw [term_eq]
  apply mul_pos (G.coverWeight_pos _ _)
  apply Finset.prod_pos
  intro e _
  cases he : ω e
  · exact closed_positive _ _ _ _ _ _
  · exact open_positive (hK e) (by simp [s,eligible,untwisted,first])

theorem odd_prob_pos (hK : ∀ e, 0 < G.K e) (f : Mask E)
    (hw : G.Odd f (fun _ => true)) : 0 < G.prob (G.Odd f) := by
  apply div_pos _ (pow_pos G.Z_pos 2)
  apply Finset.sum_pos'
  · intro ω _
    split
    · exact (G.mass_pos hK ω).le
    · exact le_rfl
  refine ⟨fun _ => true,Finset.mem_univ _,?_⟩
  simpa [hw] using G.mass_pos hK (fun _ => true)

theorem pressure_strict [Nonempty V] (hK : ∀ e, 0 < G.K e) (f : Mask E)
    (hw : G.Odd f (fun _ => true)) :
    (G.lift f).pressure < G.pressure := by
  apply sub_pos.mp
  rw [pressure_drop]
  have h := G.odd_prob_pos hK f hw
  exact div_pos (neg_pos.mpr <| Real.log_neg (by linarith [G.odd_lt_one f])
    (by linarith)) (by positivity)

/-! ## Disagreement connectivity and the truncated spin correlation -/

/-- Reachability in the occupied graph, including paths of length zero. -/
def Linked (ω : Mask E) (u v : V) := ∃ b, G.Walk (untwisted E) ω u v b

/-- Swap the sheets just on the component of the first endpoint. -/
def component (ω : Mask E) (u : V) : Spin V := fun v => decide (G.Linked ω u v)

omit [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] in
theorem component_cut (ω : Mask E) (u : V) :
    G.Cut (untwisted E) ω (G.component ω u) := by
  intro e he
  have p := Walk.edge (G:=G) (f:=untwisted E) e he
  have eq : G.Linked ω u (G.src e) ↔ G.Linked ω u (G.dst e) := by
    constructor
    · rintro ⟨_,r⟩
      exact ⟨_,r.join p⟩
    · rintro ⟨_,r⟩
      exact ⟨_,r.join p.rev⟩
  simp [component,eq,untwisted]

def diffSpin (s : Pair V) (x : V) := spin (s.1 x) - spin (s.2 x)

omit [DecidableEq V] [DecidableEq E] in
theorem occupied_diff {s : Pair V} (hn : G.term (untwisted E) s ω ≠ 0)
    {e : E} (he : ω e = true) :
    diffSpin s (G.src e) = diffSpin s (G.dst e) ∧ diffSpin s (G.src e)^2 = 4 := by
  have hh : eligible false (s.1 (G.src e)) (s.2 (G.src e)) (s.1 (G.dst e)) (s.2 (G.dst e)) := by
    by_contra h
    apply hn
    unfold term
    apply mul_eq_zero_of_right
    apply Finset.prod_eq_zero (Finset.mem_univ e)
    simp [marked,bond,openProb,he,untwisted,h]
  unfold diffSpin
  generalize s.1 (G.src e) = x, s.2 (G.src e) = y, s.1 (G.dst e) = z, s.2 (G.dst e) = w at *
  cases x <;> cases y <;> cases z <;> cases w <;> simp [eligible,first,spin] at hh ⊢ <;> norm_num

omit [DecidableEq V] [DecidableEq E] in
theorem walk_diff {s : Pair V} (hn : G.term (untwisted E) s ω ≠ 0)
    (p : G.Walk (untwisted E) ω u v b) :
    diffSpin s u = diffSpin s v ∧ (u ≠ v → diffSpin s u ^ 2 = 4) := by
  induction p with
  | nil => simp
  | edge e he =>
    obtain ⟨h,k⟩ := G.occupied_diff hn he
    exact ⟨h,fun _ => k⟩
  | rev _ ih =>
    refine ⟨ih.1.symm,fun h => ?_⟩
    rw [← ih.1]
    exact ih.2 (Ne.symm h)
  | @join x y z r t _ _ hr ht =>
    refine ⟨hr.1.trans ht.1,fun hx => ?_⟩
    by_cases hxy : x = y
    · rw [hr.1]
      exact ht.2 (hxy ▸ hx)
    · exact hr.2 hxy

def corrSum (ω : Mask E) (u v : V) : ℝ :=
  ∑ s : Pair V, G.term (untwisted E) s ω * (diffSpin s u * diffSpin s v)

omit [DecidableEq E] in
theorem corr_unlinked (hd : ¬ G.Linked ω u v) :
    G.corrSum ω u v = 0 := by
  let g := G.component ω u
  have hr : G.Linked ω u u := ⟨_,.nil u⟩
  have hu : g u = true := by simp [g,component,hr]
  have hv : g v = false := by simp [g,component,hd]
  have ht (s : Pair V) : G.term (untwisted E) (switch g s) ω = G.term (untwisted E) s ω :=
    (G.term_switch s (G.component_cut ω u)).symm
  have h : G.corrSum ω u v = -G.corrSum ω u v := by
    unfold corrSum
    rw [← Finset.sum_neg_distrib]
    apply Fintype.sum_equiv (switchEquiv g)
    intro s
    rw [show switchEquiv g s = switch g s from rfl, ht]
    simp [diffSpin,switch,first,hu,hv]
    ring
  linarith

omit [DecidableEq E] in
theorem corr_sector (ω : Mask E) (huv : u ≠ v) :
    G.corrSum ω u v = 4 * (if G.Linked ω u v then G.mass ω else 0) := by
  by_cases h : G.Linked ω u v
  · rw [ite_eq_left h]
    obtain ⟨b,p⟩ := h
    unfold corrSum mass
    rw [Finset.mul_sum]
    apply Fintype.sum_congr
    intro s
    by_cases h0 : G.term (untwisted E) s ω = 0
    · simp [h0]
    obtain ⟨hs,h4⟩ := G.walk_diff h0 p
    rw [← hs,← sq,h4 huv,mul_comm]
  · rw [ite_eq_right h,mul_zero,G.corr_unlinked h]

/-- Ordinary unnormalized moment, single-copy Ising law. -/
def moment (a : Spin V → ℝ) := ∑ s, G.weight s * a s

def mean (u : V) := G.moment (fun s => spin (s u)) / G.Z

def covariance (u v : V) :=
  G.moment (fun s => spin (s u) * spin (s v)) / G.Z - G.mean u * G.mean v

omit [DecidableEq E] in
theorem moment_product (a b : Spin V → ℝ) :
    G.moment a * G.moment b =
      ∑ s : Pair V, G.weight s.1 * a s.1 * (G.weight s.2 * b s.2) := by
  unfold moment
  rw [Fintype.sum_mul_sum,Fintype.sum_prod_type]

omit [DecidableEq E] in
theorem replica_covariance (u v : V) :
    (∑ s : Pair V, G.weight s.1 * G.weight s.2 * (diffSpin s u * diffSpin s v)) =
      2 * G.Z^2 * G.covariance u v := by
  let a := fun s : Spin V => spin (s u)
  let b := fun s : Spin V => spin (s v)
  let c := fun s : Spin V => a s * b s
  let d := fun _ : Spin V => (1:ℝ)
  have hd : G.moment d = G.Z := by simp [moment,d,Z]
  have he : 2 * G.Z^2 * G.covariance u v =
      G.moment c * G.moment d - G.moment a * G.moment b -
      G.moment b * G.moment a + G.moment d * G.moment c := by
    rw [hd]
    change 2 * G.Z^2 * (G.moment c / G.Z - G.moment a / G.Z * (G.moment b / G.Z)) = _
    have hz := G.Z_pos.ne'
    field_simp
    ring
  rw [he]
  simp_rw [moment_product,← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
  apply Fintype.sum_congr
  intro s
  dsimp [a,b,c,d,diffSpin]
  ring

theorem corr_total (u v : V) :
    ∑ ω, G.corrSum ω u v = 2 * G.Z^2 * G.covariance u v := by
  unfold corrSum
  rw [Finset.sum_comm,← replica_covariance]
  simp_rw [← Finset.sum_mul,sum_term,ordinary_pair]

/-- At distinct sites, the probability of an occupied disagreement path
is half the truncated spin correlation. At identical sites our zero-length
walk is automatic, so this formulation explicitly excludes that case. -/
theorem connection_probability (huv : u ≠ v) :
    G.prob (fun ω => G.Linked ω u v) = G.covariance u v / 2 := by
  have h := G.corr_total u v
  simp_rw [fun ω => G.corr_sector ω huv, ← Finset.mul_sum] at h
  unfold prob
  rw [div_eq_iff (pow_ne_zero 2 G.Z_pos.ne')]
  linarith

theorem covariance_nonnegative (hK : ∀ e, 0 ≤ G.K e) (huv : u ≠ v) :
    0 ≤ G.covariance u v := by
  have h := G.prob_nonneg hK (fun ω => G.Linked ω u v)
  rw [G.connection_probability huv] at h
  linarith

end Graph

/-! ## Ferromagnetic activation and positive association

Use a binary linear constraint at each field site or edge. An active
coupling K gives weight exp K if its constraint holds and exp (-K) if
it fails. A subset of active constraints can be occupied, in which case
all occupied constraints must hold. The proof below derives the lattice
inequality on the occupied subset, and supermodularity and monotonicity
of the partition function in the set of active couplings.
-/

open scoped Classical

/-- Pointwise multiplication of ±1-valued spins. -/
def times (s t : Spin V) : Spin V := fun i => !(xor (s i) (t i))

theorem times_twice (t : Spin V) : Function.Involutive (times t) := by
  intro s
  funext i
  simp only [times]
  cases t i <;> cases s i <;> rfl

def timesEquiv (t : Spin V) : Spin V ≃ Spin V :=
  ⟨times t,times t,times_twice t,times_twice t⟩

structure Family (V I : Type*) where
  J : I → ℝ
  fail : I → Spin V → Bool
  linear : ∀ i s t, fail i (times s t) = xor (fail i s) (fail i t)

namespace Family

variable {V I : Type*} (C : Family V I)

def Sat (X : Mask I) (s : Spin V) := ∀ i, X i = true → C.fail i s = false

def ok (X : Mask I) (s : Spin V) : ℝ := if C.Sat X s then 1 else 0

theorem ok_nonneg (X : Mask I) (s : Spin V) : 0 ≤ C.ok X s := by
  unfold ok
  split <;> norm_num

theorem sat_shift {X : Mask I} {t : Spin V} (ht : C.Sat X t) (s : Spin V) :
    C.Sat X (times t s) ↔ C.Sat X s := by
  unfold Sat
  constructor <;> intro h i hi <;> specialize h i hi <;> simpa [C.linear,ht i hi] using h

theorem sat_union (X Y : Mask I) (s : Spin V) :
    C.Sat (X ⊔ Y) s ↔ C.Sat X s ∧ C.Sat Y s := by
  unfold Sat
  simp only [Pi.sup_apply]
  constructor
  · intro h
    exact ⟨fun i hi => h i (by rw [hi]; cases Y i <;> rfl),
      fun i hi => h i (by rw [hi]; cases X i <;> rfl)⟩
  rintro ⟨h,k⟩ i hi
  by_cases hx : X i = true
  · exact h i hx
  exact k i (by cases hx' : X i <;> cases hy : Y i <;> simp_all)

theorem sat_meet {X Y : Mask I} {s t : Spin V} (h : C.Sat X s) (k : C.Sat Y (times t s)) :
    C.Sat (X ⊓ Y) t := by
  intro i hi
  have hxy : X i = true ∧ Y i = true := by
    rw [Pi.inf_apply] at hi
    cases hx : X i <;> cases hy : Y i <;> simp_all
  simpa [C.linear,h i hxy.1] using k i hxy.2

variable [Fintype V] [DecidableEq V]

def count (X : Mask I) := ∑ s, C.ok X s

theorem count_nonneg (X : Mask I) : 0 ≤ C.count X :=
  Finset.sum_nonneg fun s _ => C.ok_nonneg X s

/-- In a fiber with fixed product t, every nonempty intersection is a
translate of the solutions of the union. -/
theorem fiber (X Y : Mask I) (t : Spin V) :
    ∑ s, C.ok X s * C.ok Y (times t s) ≤ C.ok (X ⊓ Y) t * C.count (X ⊔ Y) := by
  by_cases hex : ∃ r, C.Sat X r ∧ C.Sat Y (times t r)
  · obtain ⟨r,h,k⟩ := hex
    rw [show C.ok (X ⊓ Y) t = 1 by simp [ok,C.sat_meet h k],one_mul]
    apply le_of_eq
    apply Fintype.sum_equiv (timesEquiv r)
    intro s
    have eq : times (times t r) (times r s) = times t s := by
      funext i
      simp only [times]
      cases t i <;> cases r i <;> cases s i <;> rfl
    have hy := C.sat_shift k (times r s)
    rw [eq] at hy
    rw [show timesEquiv r s = times r s from rfl]
    simp only [ok,C.sat_union,C.sat_shift h,← hy]
    split_ifs <;> simp_all
  · apply le_trans _ (mul_nonneg (C.ok_nonneg _ _) (C.count_nonneg _))
    apply Finset.sum_nonpos
    intro s _
    by_cases hs : C.Sat X s
    · simp [ok,show ¬ C.Sat Y (times t s) from fun k => hex ⟨s,hs,k⟩]
    · simp [ok,hs]

theorem count_lattice (X Y : Mask I) :
    C.count X * C.count Y ≤ C.count (X ⊓ Y) * C.count (X ⊔ Y) := by
  calc
    _ = ∑ t, ∑ s, C.ok X s * C.ok Y (times t s) := by
      rw [Finset.sum_comm]
      unfold count
      rw [Fintype.sum_mul_sum]
      apply Fintype.sum_congr
      intro s
      symm
      apply Fintype.sum_equiv (timesEquiv s)
      intro t
      have ht : times t s = timesEquiv s t := by
        funext i
        change Bool.not (xor (t i) (s i)) = Bool.not (xor (s i) (t i))
        rw [Bool.xor_comm]
      rw [ht]
    _ ≤ ∑ t, C.ok (X ⊓ Y) t * C.count (X ⊔ Y) := Finset.sum_le_sum fun t _ => C.fiber X Y t
    _ = _ := by rw [← Finset.sum_mul]; rfl

/-- The sum of a spin character on any solution subgroup is nonnegative.
Either it is constant one, or multiplication by a violating solution
cancels the sum exactly. -/
theorem character_nonneg (X : Mask I) (i : I) :
    0 ≤ ∑ s, C.ok X s * (if C.fail i s then (-1:ℝ) else 1) := by
  by_cases h : ∃ t, C.Sat X t ∧ C.fail i t = true
  · obtain ⟨t,ht,hi⟩ := h
    let f := fun s => C.ok X s * (if C.fail i s then (-1:ℝ) else 1)
    have eq : (∑ s, f s) = -∑ s, f s := by
      rw [← Finset.sum_neg_distrib]
      apply Fintype.sum_equiv (timesEquiv t)
      intro s
      rw [show timesEquiv t s = times t s from rfl]
      cases hs : C.fail i s <;> simp [f,ok,C.sat_shift ht,C.linear,hi,hs]
    change 0 ≤ ∑ s, f s
    linarith
  · apply Finset.sum_nonneg
    intro s _
    by_cases hs : C.Sat X s
    · simp [ok,hs,show C.fail i s ≠ true from fun hn => h ⟨s,hs,hn⟩]
    · simp [ok,hs]

/-- Local factor for a parameter switched on by a and occupied when b. -/
def coeff (J : ℝ) (a b : Bool) : ℝ :=
  if a then if b then Real.exp J - Real.exp (-J) else Real.exp (-J)
  else if b then 0 else 1

theorem coeff_nonneg {J : ℝ} (h : 0 ≤ J) (a b : Bool) : 0 ≤ coeff J a b := by
  have he := Real.exp_le_exp.mpr (show -J ≤ J by linarith)
  cases a <;> cases b <;> simp [coeff, (Real.exp_pos (-J)).le, sub_nonneg.mpr he]

theorem coeff_lattice {J : ℝ} (h : 0 ≤ J) (a b x y : Bool) :
    coeff J a x * coeff J b y ≤ coeff J (a ⊓ b) (x ⊓ y) * coeff J (a ⊔ b) (x ⊔ y) := by
  cases a <;> cases b <;> cases x <;> cases y <;>
    norm_num [coeff,show (false ⊓ true) = false by rfl,show (false ⊔ true) = true by rfl,
      show (true ⊓ false) = false by rfl,show (true ⊔ false) = true by rfl,mul_comm]
  all_goals exact h

/-- Occupying a violated constraint has zero weight. -/
def markedFactor (J : ℝ) (a b z : Bool) : ℝ :=
  if b && z then 0 else coeff J a b

def factor (J : ℝ) (a z : Bool) : ℝ :=
  Real.exp ((if a then J else 0) * (if z then -1 else 1))

theorem marked_sum (J : ℝ) (a z : Bool) :
    ∑ b, markedFactor J a b z = factor J a z := by
  rw [Fintype.sum_bool]
  cases a <;> cases z <;> simp [markedFactor,factor,coeff]

variable [Fintype I]

def amp (S : Mask I) (s : Spin V) := ∏ i, factor (C.J i) (S i) (C.fail i s)
def pre (S X : Mask I) := ∏ i, coeff (C.J i) (S i) (X i)
def rc (S X : Mask I) := C.pre S X * C.count X
def part (S : Mask I) := ∑ s, C.amp S s

omit [DecidableEq V] [Fintype V] in
theorem sector_eq (S X : Mask I) (s : Spin V) :
    (∏ i, markedFactor (C.J i) (S i) (X i) (C.fail i s)) = C.pre S X * C.ok X s := by
  by_cases h : C.Sat X s
  · simp only [ok,h,↓reduceIte,mul_one]
    apply Fintype.prod_congr
    intro i
    cases he : X i
    · simp [markedFactor]
    · simp [markedFactor,h i he]
  · simp only [ok,h,↓reduceIte,mul_zero]
    unfold Sat at h
    push Not at h
    obtain ⟨i,hi,hz⟩ := h
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    simp [markedFactor,hi,hz]

omit [DecidableEq V] [Fintype V] in
theorem pre_nonneg (h : ∀ i, 0 ≤ C.J i) (S X : Mask I) : 0 ≤ C.pre S X :=
  Finset.prod_nonneg fun i _ => coeff_nonneg (h i) _ _

theorem rc_nonneg (h : ∀ i, 0 ≤ C.J i) (S : Mask I) : 0 ≤ C.rc S :=
  fun X => mul_nonneg (C.pre_nonneg h S X) (C.count_nonneg X)

theorem rc_lattice (h : ∀ i, 0 ≤ C.J i) (S T X Y : Mask I) :
    C.rc S X * C.rc T Y ≤ C.rc (S ⊓ T) (X ⊓ Y) * C.rc (S ⊔ T) (X ⊔ Y) := by
  unfold rc
  rw [mul_mul_mul_comm,mul_mul_mul_comm (C.pre (S ⊓ T) _)]
  refine mul_le_mul ?_ (C.count_lattice X Y) (mul_nonneg (C.count_nonneg _) (C.count_nonneg _))
    (mul_nonneg (C.pre_nonneg h _ _) (C.pre_nonneg h _ _))
  unfold pre
  rw [← Finset.prod_mul_distrib,← Finset.prod_mul_distrib]
  apply Finset.prod_le_prod₀
  · exact fun i _ => mul_nonneg (coeff_nonneg (h i) _ _) (coeff_nonneg (h i) _ _)
  · exact fun i _ => coeff_lattice (h i) _ _ _ _

theorem part_pos (S : Mask I) : 0 < C.part S := by
  apply Finset.sum_pos _ Finset.univ_nonempty
  intro s _
  exact Finset.prod_pos fun _ _ => Real.exp_pos _

variable [DecidableEq I]

omit [DecidableEq V] [Fintype V] in
theorem amp_expand (S : Mask I) (s : Spin V) :
    C.amp S s = ∑ X, C.pre S X * C.ok X s := by
  let p := fun i b => markedFactor (C.J i) (S i) b (C.fail i s)
  unfold amp
  simp_rw [← marked_sum,← sector_eq]
  exact Fintype.prod_sum (κ:=fun _ : I => Bool) p

theorem part_rc (S : Mask I) : C.part S = ∑ X, C.rc S X := by
  unfold part
  simp_rw [amp_expand]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum]
  rfl

theorem part_lattice (h : ∀ i, 0 ≤ C.J i) (S T : Mask I) :
    C.part S * C.part T ≤ C.part (S ⊓ T) * C.part (S ⊔ T) := by
  simp_rw [part_rc]
  exact four_functions_theorem_univ _ _ _ _ (C.rc_nonneg h S) (C.rc_nonneg h T)
    (C.rc_nonneg h _) (C.rc_nonneg h _) (C.rc_lattice h S T)

theorem first_inequality (h : ∀ i, 0 ≤ C.J i) (S : Mask I) (i : I) :
    0 ≤ ∑ s, C.amp S s * (if C.fail i s then (-1:ℝ) else 1) := by
  simp_rw [amp_expand, Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum]
  exact Finset.sum_nonneg fun X _ => mul_nonneg (C.pre_nonneg h S X) (C.character_nonneg X i)

theorem part_mono (h : ∀ i, 0 ≤ C.J i) : Monotone C.part := by
  intro S T hST
  let d := fun i => (if T i then C.J i else 0) - (if S i then C.J i else 0)
  have hd (i : I) : 0 ≤ d i := by
    have hx := Bool.le_iff_imp.mp (hST i)
    dsimp [d]
    cases hs : S i <;> cases ht : T i <;> simp [hs,ht,h i] at hx ⊢
  let sign := fun i s => if C.fail i s then (-1:ℝ) else 1
  let gain := fun s => ∑ i, d i * sign i s
  have hg : 0 ≤ ∑ s, C.amp S s * gain s := by
    dsimp only [gain]
    simp_rw [Finset.mul_sum,mul_left_comm (C.amp S _) (d _)]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum]
    exact Finset.sum_nonneg fun i _ => mul_nonneg (hd i) (C.first_inequality h S i)
  have ha (s : Spin V) : C.amp T s = C.amp S s * Real.exp (gain s) := by
    unfold amp
    dsimp only [gain]
    rw [Real.exp_sum,← Finset.prod_mul_distrib]
    apply Fintype.prod_congr
    intro i
    dsimp [factor,d,sign]
    rw [← Real.exp_add]
    congr 1
    ring
  calc
    C.part S ≤ (∑ s, C.amp S s * gain s) + C.part S := le_add_of_nonneg_left hg
    _ ≤ C.part T := by
      unfold part
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro s _
      rw [ha]
      have hpos : 0 < C.amp S s := Finset.prod_pos fun _ _ => Real.exp_pos _
      simpa [mul_add] using mul_le_mul_of_nonneg_left (Real.add_one_le_exp (gain s)) hpos.le

/-- Increasing nonnegative observables of the occupied constraints. -/
def avg (S : Mask I) (A : Mask I → ℝ) := (∑ X, C.rc S X * A X) / C.part S

theorem avg_nonneg (h : ∀ i, 0 ≤ C.J i) (S : Mask I) {A : Mask I → ℝ} (ha : 0 ≤ A) :
    0 ≤ C.avg S A :=
  div_nonneg (Finset.sum_nonneg fun X _ => mul_nonneg (C.rc_nonneg h S X) (ha X)) (C.part_pos S).le

theorem avg_mono (h : ∀ i, 0 ≤ C.J i) {A : Mask I → ℝ} (ha : 0 ≤ A) (ma : Monotone A)
    {S T : Mask I} (hst : S ≤ T) : C.avg S A ≤ C.avg T A := by
  unfold avg
  rw [div_le_div_iff₀ (C.part_pos S) (C.part_pos T),mul_comm _ (C.part S),part_rc,part_rc]
  apply four_functions_theorem_univ
  · exact fun x => mul_nonneg (C.rc_nonneg h _ x) (ha x)
  · exact C.rc_nonneg h _
  · exact C.rc_nonneg h _
  · exact fun x => mul_nonneg (C.rc_nonneg h _ x) (ha x)
  intro x y
  have hxy := C.rc_lattice h S T x y
  rw [inf_eq_left.mpr hst,sup_eq_right.mpr hst] at hxy
  rw [mul_right_comm,← mul_assoc (C.rc S (x ⊓ y))]
  exact mul_le_mul hxy (ma le_sup_left) (ha x)
    (mul_nonneg (C.rc_nonneg h _ _) (C.rc_nonneg h _ _))

theorem avg_assoc (h : ∀ i, 0 ≤ C.J i) (S : Mask I) {A B : Mask I → ℝ}
    (ha : 0 ≤ A) (hb : 0 ≤ B) (ma : Monotone A) (mb : Monotone B) :
    C.avg S A * C.avg S B ≤ C.avg S (fun X => A X * B X) := by
  have hr (x y : Mask I) : C.rc S x * C.rc S y ≤ C.rc S (x ⊓ y) * C.rc S (x ⊔ y) := by
    simpa using C.rc_lattice h S S x y
  have hp := C.part_pos S
  unfold avg
  rw [div_mul_div_comm]
  apply (div_le_div_iff₀ (mul_pos hp hp) hp).mpr
  rw [← mul_assoc _ (C.part S)]
  apply mul_le_mul_of_nonneg_right _ hp.le
  rw [mul_comm _ (C.part S),part_rc]
  exact fkg A B (C.rc S) (C.rc_nonneg h S) ha hb ma mb hr

end Family

namespace Graph

variable {V E : Type*} (G : Graph V E)

/-- Constraints on the agreement sites carry the doubled field. -/
def agr : Family V (V ⊕ E) where
  J := Sum.elim (fun v => 2 * G.h v) (fun e => 2 * G.K e)
  fail := Sum.elim (fun v s => !(s v)) (fun e s => xor (s (G.src e)) (s (G.dst e)))
  linear := by
    rintro (v|e) s t
    · simp only [Sum.elim_inl,times]
      cases s v <;> cases t v <;> rfl
    · simp only [Sum.elim_inr,times]
      cases s (G.src e) <;> cases t (G.src e) <;>
        cases s (G.dst e) <;> cases t (G.dst e) <;> rfl

/-- Only the edges inside the disagreement set can be marked. -/
def dis : Family V E where
  J := fun e => 2 * G.K e
  fail := fun e s => xor (s (G.src e)) (s (G.dst e))
  linear := by
    intro e s t
    simp only [times]
    cases s (G.src e) <;> cases t (G.src e) <;>
      cases s (G.dst e) <;> cases t (G.dst e) <;> rfl

def onAgr (D : Spin V) : Mask (V ⊕ E) :=
  Sum.elim (fun v => !(D v)) (fun e => !(D (G.src e)) && !(D (G.dst e)))

def onDis (D : Spin V) : Mask E := fun e => D (G.src e) && D (G.dst e)

theorem dis_pos (hK : ∀ e, 0 ≤ G.K e) : ∀ i, 0 ≤ G.dis.J i :=
  fun e => mul_nonneg (by norm_num) (hK e)

theorem agr_pos (hK : ∀ e, 0 ≤ G.K e) (hh : ∀ v, 0 ≤ G.h v) : ∀ i, 0 ≤ G.agr.J i := by
  rintro (v|e)
  · exact mul_nonneg (by norm_num) (hh v)
  · exact mul_nonneg (by norm_num) (hK e)

theorem onDis_mono : Monotone G.onDis := by
  intro D L h e
  rw [Bool.le_iff_imp]
  simp only [onDis,Bool.and_eq_true]
  exact fun ⟨hx,hy⟩ => ⟨Bool.le_iff_imp.mp (h _) hx,Bool.le_iff_imp.mp (h _) hy⟩

theorem onAgr_anti : Antitone G.onAgr := by
  intro D L h i
  have hx (v : V) : (!L v) = true → (!D v) = true := by
    have hy := Bool.le_iff_imp.mp (h v)
    cases he : D v <;> cases hf : L v <;> simp [he,hf] at hy ⊢
  rw [Bool.le_iff_imp]
  rcases i with v|e
  · exact hx v
  · simp only [onAgr,Sum.elim_inr,Bool.and_eq_true]
    exact fun ⟨ha,hb⟩ => ⟨hx _ ha,hx _ hb⟩

theorem onDis_inf (D L : Spin V) :
    G.onDis (D ⊓ L) = G.onDis D ⊓ G.onDis L := by
  funext e
  simp only [onDis,Pi.inf_apply]
  cases D (G.src e) <;> cases D (G.dst e) <;> cases L (G.src e) <;> cases L (G.dst e) <;> rfl

theorem onAgr_sup (D L : Spin V) :
    G.onAgr (D ⊔ L) = G.onAgr D ⊓ G.onAgr L := by
  funext i
  rcases i with v|e
  · simp only [onAgr,Pi.inf_apply,Pi.sup_apply,Sum.elim_inl]
    cases D v <;> cases L v <;> rfl
  · simp only [onAgr,Pi.inf_apply,Pi.sup_apply,Sum.elim_inr]
    cases D (G.src e) <;> cases D (G.dst e) <;> cases L (G.src e) <;> cases L (G.dst e) <;> rfl

def paired (D s : Spin V) : Pair V := (s,fun v => xor (s v) (D v))

def byDis (V : Type*) : (Spin V × Spin V) ≃ Pair V where
  toFun p := paired p.1 p.2
  invFun p := (fun v => xor (p.1 v) (p.2 v),p.1)
  left_inv p := by ext v <;> simp [paired]
  right_inv p := by ext v <;> simp [paired]

theorem field_split (h : ℝ) (x a : Bool) :
    field h x * field h (xor x a) = Family.factor (2*h) (!a) (!x) := by
  cases x <;> cases a <;> simp [field,spin,Family.factor,← Real.exp_add] <;> ring

theorem edge_split (K : ℝ) (x y a b c : Bool) :
    marked K false x (xor x a) y (xor y b) c =
      Family.factor (2*K) ((!a) && (!b)) (xor x y) *
      Family.markedFactor (2*K) (a && b) c (xor x y) := by
  have hk : Real.exp K * Real.exp K = Real.exp (2*K) := by rw [← Real.exp_add,two_mul]
  have hl : Real.exp (-K) * Real.exp (-K) = Real.exp (-(2*K)) := by
    rw [← Real.exp_add,two_mul,neg_add]
  have hu : Real.exp (2*K) * Real.exp (-(4*K)) = Real.exp (-(2*K)) := by
    rw [← Real.exp_add]; congr 1; ring
  have hx : Real.exp K * Real.exp (-K) = 1 := by rw [← Real.exp_add]; simp
  cases x <;> cases y <;> cases a <;> cases b <;> cases c <;>
    simp [marked,edge,interaction,bond,openProb,eligible,first,spin,Family.factor,
      Family.markedFactor,Family.coeff,hk,hl,hx,mul_comm (Real.exp (-K)) (Real.exp K),
      mul_sub,hu]

variable [Fintype V] [Fintype E]

/-- Reindex the spin pair by the disagreement set and the first spin. -/
theorem term_split (D s : Spin V) (ω : Mask E) :
    G.term (untwisted E) (paired D s) ω =
      G.agr.amp (G.onAgr D) s * (G.dis.pre (G.onDis D) ω * G.dis.ok ω s) := by
  rw [← Family.sector_eq]
  unfold term pairFields Family.amp
  rw [Fintype.prod_sum_type]
  simp only [paired,untwisted,field_split,edge_split,Finset.prod_mul_distrib]
  rw [mul_assoc]
  rfl

theorem agr_switch (D : Spin V) (s : Pair V) :
    G.agr.amp (G.onAgr D) (switch D s).1 = G.agr.amp (G.onAgr D) s.1 := by
  apply Fintype.prod_congr
  rintro (v|e)
  · cases hv : D v <;> simp [agr,onAgr,switch,first,hv,Family.factor]
  · cases hx : D (G.src e) <;> cases hy : D (G.dst e) <;>
      simp [agr,onAgr,switch,first,hx,hy,Family.factor]

omit [Fintype V] in
theorem dis_switch (D : Spin V) (s : Pair V) (ω : Mask E) :
    G.dis.pre (G.onDis D) ω * G.dis.ok ω (switch D s).2 =
      G.dis.pre (G.onDis D) ω * G.dis.ok ω s.1 := by
  rw [← Family.sector_eq,← Family.sector_eq]
  apply Fintype.prod_congr
  intro e
  cases hx : D (G.src e) <;> cases hy : D (G.dst e) <;> cases h : ω e <;>
    simp [dis,onDis,switch,first,hx,hy,Family.markedFactor,Family.coeff]

variable [DecidableEq V]

def row (D : Spin V) (ω : Mask E) := ∑ s, G.term (untwisted E) (paired D s) ω

theorem row_product (D : Spin V) (ω : Mask E) :
    (Fintype.card (Spin V) : ℝ) * G.row D ω =
      G.agr.part (G.onAgr D) * G.dis.rc (G.onDis D) ω := by
  let A := fun s => G.agr.amp (G.onAgr D) s
  let B := fun s => G.dis.pre (G.onDis D) ω * G.dis.ok ω s
  have hB : ∑ s, B s = G.dis.rc (G.onDis D) ω := by
    dsimp [B]
    rw [← Finset.mul_sum]
    rfl
  calc
    _ = ∑ p : Pair V, A p.1 * B p.1 := by
      rw [Fintype.sum_prod_type]
      simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← Finset.mul_sum]
      unfold row
      simp_rw [term_split]
      rfl
    _ = ∑ p : Pair V, A p.1 * B p.2 := by
      apply Fintype.sum_equiv (switchEquiv D)
      intro s
      rw [show switchEquiv D s = switch D s from rfl]
      exact congrArg₂ (· * ·) (G.agr_switch D s).symm (G.dis_switch D s ω).symm
    _ = _ := by
      rw [← hB,Fintype.sum_prod_type,← Fintype.sum_mul_sum]
      rfl

theorem mass_rows (ω : Mask E) : G.mass ω = ∑ D, G.row D ω := by
  unfold mass row
  rw [← Fintype.sum_prod_type (fun p : Spin V × Spin V => G.term (untwisted E) (paired p.1 p.2) ω)]
  symm
  exact Fintype.sum_equiv (byDis V) _ _ (fun _ => rfl)

/-- Marginal unnormalized mass of the disagreement set D. The denominator
removes the unconstrained spins counted in both full-vertex partition sums. -/
def prior (D : Spin V) :=
  G.agr.part (G.onAgr D) * G.dis.part (G.onDis D) / (Fintype.card (Spin V) : ℝ)

theorem prior_pos (D : Spin V) : 0 < G.prior D :=
  div_pos (mul_pos (Family.part_pos _ _) (Family.part_pos _ _)) (by positivity)

variable [DecidableEq E]

theorem prior_lattice (hK : ∀ e, 0 ≤ G.K e) (hh : ∀ v, 0 ≤ G.h v) (D L : Spin V) :
    G.prior D * G.prior L ≤ G.prior (D ⊓ L) * G.prior (D ⊔ L) := by
  have ha := G.agr_pos hK hh
  have hd := G.dis_pos hK
  have hu : G.onAgr D ⊔ G.onAgr L ≤ G.onAgr (D ⊓ L) :=
    sup_le (G.onAgr_anti inf_le_left) (G.onAgr_anti inf_le_right)
  have hv : G.onDis D ⊔ G.onDis L ≤ G.onDis (D ⊔ L) :=
    sup_le (G.onDis_mono le_sup_left) (G.onDis_mono le_sup_right)
  unfold prior
  rw [div_mul_div_comm,div_mul_div_comm]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [mul_mul_mul_comm,mul_mul_mul_comm (G.agr.part (G.onAgr (D ⊓ L)))]
  refine mul_le_mul ?_ ?_ (mul_nonneg (Family.part_pos _ _).le (Family.part_pos _ _).le)
    (mul_nonneg (Family.part_pos _ _).le (Family.part_pos _ _).le)
  · rw [G.onAgr_sup,mul_comm (G.agr.part (G.onAgr (D ⊓ L)))]
    exact (G.agr.part_lattice ha _ _).trans
      (mul_le_mul_of_nonneg_left (G.agr.part_mono ha hu) (Family.part_pos _ _).le)
  · rw [G.onDis_inf]
    exact (G.dis.part_lattice hd _ _).trans
      (mul_le_mul_of_nonneg_left (G.dis.part_mono hd hv) (Family.part_pos _ _).le)

theorem row_avg (D : Spin V) (A : Mask E → ℝ) :
    ∑ ω, G.row D ω * A ω = G.prior D * G.dis.avg (G.onDis D) A := by
  unfold prior Family.avg
  have hp := G.dis.part_pos (G.onDis D)
  have hn : 0 < (Fintype.card (Spin V) : ℝ) := by positivity
  apply mul_left_cancel₀ hn.ne'
  rw [Finset.mul_sum]
  simp_rw [← mul_assoc (Fintype.card (Spin V) : ℝ) (G.row D _),G.row_product,
    mul_assoc (G.agr.part _) (G.dis.rc _ _),← Finset.mul_sum]
  field_simp

theorem prior_eq (D : Spin V) : ∑ ω, G.row D ω = G.prior D := by
  have h := G.row_avg D (fun _ => 1)
  simpa [Family.avg,← Family.part_rc, (G.dis.part_pos (G.onDis D)).ne'] using h

theorem sum_prior : ∑ D, G.prior D = G.Z^2 := by
  rw [← G.sum_mass]
  simp_rw [mass_rows,← prior_eq]
  rw [Finset.sum_comm]

theorem mass_avg (A : Mask E → ℝ) :
    ∑ ω, G.mass ω * A ω = ∑ D, G.prior D * G.dis.avg (G.onDis D) A := by
  simp_rw [mass_rows,Finset.sum_mul,← row_avg]
  rw [Finset.sum_comm]

/-- Positive association of all nonnegative increasing observables of the
disagreement bonds, including arbitrary collections of overlapping paths. -/
theorem association (hK : ∀ e, 0 ≤ G.K e) (hh : ∀ v, 0 ≤ G.h v)
    {A B : Mask E → ℝ} (ha : 0 ≤ A) (hb : 0 ≤ B) (ma : Monotone A) (mb : Monotone B) :
    (∑ ω, G.mass ω * A ω) * (∑ ω, G.mass ω * B ω) ≤
      G.Z^2 * ∑ ω, G.mass ω * (A ω * B ω) := by
  let a := fun D => G.dis.avg (G.onDis D) A
  let b := fun D => G.dis.avg (G.onDis D) B
  have hd := G.dis_pos hK
  have h1 : 0 ≤ a := fun D => G.dis.avg_nonneg hd _ ha
  have h2 : 0 ≤ b := fun D => G.dis.avg_nonneg hd _ hb
  have m1 : Monotone a := fun _ _ h => G.dis.avg_mono hd ha ma (G.onDis_mono h)
  have m2 : Monotone b := fun _ _ h => G.dis.avg_mono hd hb mb (G.onDis_mono h)
  rw [G.mass_avg A,G.mass_avg B, G.mass_avg (fun ω => A ω * B ω),← G.sum_prior]
  refine (fkg a b G.prior (fun D => (G.prior_pos D).le) h1 h2 m1 m2
    (G.prior_lattice hK hh)).trans ?_
  apply mul_le_mul_of_nonneg_left _ (Finset.sum_nonneg fun D _ => (G.prior_pos D).le)
  apply Finset.sum_le_sum
  intro D _
  exact mul_le_mul_of_nonneg_left (G.dis.avg_assoc hd _ ha hb ma mb) (G.prior_pos D).le

def ind (A : Mask E → Prop) (ω : Mask E) : ℝ := if A ω then 1 else 0

omit [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E] in
theorem ind_pos (A : Mask E → Prop) : 0 ≤ ind A := by
  intro ω
  change 0 ≤ ind A ω
  unfold ind
  split <;> norm_num

omit [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E] in
theorem ind_mono {A : Mask E → Prop} (h : Monotone A) : Monotone (ind A) := by
  intro ω η he
  have himp : A ω → A η := h he
  unfold ind
  split_ifs <;> norm_num
  all_goals tauto

theorem prob_ind (A : Mask E → Prop) :
    G.prob A = (∑ ω, G.mass ω * ind A ω) / G.Z^2 := by
  unfold prob
  congr 1
  apply Fintype.sum_congr
  intro ω
  by_cases h : A ω <;> simp [ind,h]

theorem increasing_events (hK : ∀ e, 0 ≤ G.K e) (hh : ∀ v, 0 ≤ G.h v)
    {A B : Mask E → Prop} (ma : Monotone A) (mb : Monotone B) :
    G.prob A * G.prob B ≤ G.prob (fun ω => A ω ∧ B ω) := by
  have hz := pow_pos G.Z_pos 2
  have he : ind (fun ω => A ω ∧ B ω) = fun ω => ind A ω * ind B ω := by
    funext ω
    by_cases ha : A ω <;> by_cases hb : B ω <;> simp [ind,ha,hb]
  rw [prob_ind,prob_ind,prob_ind,he,div_mul_div_comm]
  apply (div_le_div_iff₀ (mul_pos hz hz) hz).mpr
  rw [← mul_assoc _ (G.Z^2)]
  apply mul_le_mul_of_nonneg_right _ hz.le
  rw [mul_comm _ (G.Z^2)]
  exact G.association hK hh (ind_pos A) (ind_pos B) (ind_mono ma) (ind_mono mb)

/-! ## Subadditivity of pressure drops under composition of signatures -/

theorem prob_union (A B : Mask E → Prop) :
    G.prob (fun ω => A ω ∨ B ω) =
      G.prob A + G.prob B - G.prob (fun ω => A ω ∧ B ω) := by
  unfold prob
  rw [← add_div,← sub_div,← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
  congr 1
  apply Fintype.sum_congr
  intro ω
  by_cases ha : A ω <;> by_cases hb : B ω <;> simp [ha,hb]

variable {G}

omit [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] in
theorem Walk.enlarge {u v : V} {f ω η : Mask E} {b : Bool} (p : G.Walk f ω u v b)
    (h : ω ≤ η) : G.Walk f η u v b := by
  induction p with
  | nil => exact .nil _
  | edge e he => exact .edge e (Bool.le_iff_imp.mp (h e) he)
  | rev _ ih => exact ih.rev
  | join _ _ ih ij => exact ih.join ij

variable (G)

omit [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] in
theorem odd_mono (f : Mask E) : Monotone (G.Odd f) := by
  intro ω η h
  rintro ⟨u,p⟩
  exact ⟨u,p.enlarge h⟩

omit [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] in
theorem linked_mono (u v : V) : Monotone (fun ω => G.Linked ω u v) := by
  intro ω η h
  rintro ⟨b,p⟩
  exact ⟨b,p.enlarge h⟩

def combine (f g : Mask E) : Mask E := fun e => xor (f e) (g e)

omit [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] in
theorem odd_combine (f g ω : Mask E) :
    G.Odd (combine f g) ω → G.Odd f ω ∨ G.Odd g ω := by
  intro ho
  by_contra hf
  obtain ⟨a,ha⟩ := cut_of_no_odd (show ¬G.Odd f ω from fun h => hf (.inl h))
  obtain ⟨b,hb⟩ := cut_of_no_odd (show ¬G.Odd g ω from fun h => hf (.inr h))
  apply Cut.no_odd (g:=combine a b) _ ho
  intro e he
  unfold combine
  rw [← ha e he,← hb e he]
  cases a (G.src e) <;> cases a (G.dst e) <;>
    cases b (G.src e) <;> cases b (G.dst e) <;> rfl

theorem even_supermultiplicative (hK : ∀ e, 0 ≤ G.K e) (hh : ∀ v, 0 ≤ G.h v)
    (f g : Mask E) :
    (1 - G.prob (G.Odd f)) * (1 - G.prob (G.Odd g)) ≤
      1 - G.prob (G.Odd (combine f g)) := by
  have h := G.prob_mono hK (B:=fun ω => G.Odd f ω ∨ G.Odd g ω) (G.odd_combine f g)
  rw [prob_union] at h
  have k := G.increasing_events hK hh (G.odd_mono f) (G.odd_mono g)
  linarith

theorem pressure_subadditive [Nonempty V] (hK : ∀ e, 0 ≤ G.K e) (hh : ∀ v, 0 ≤ G.h v)
    (f g : Mask E) :
    G.pressure - (G.lift (combine f g)).pressure ≤
      (G.pressure - (G.lift f).pressure) + (G.pressure - (G.lift g).pressure) := by
  have hf := sub_pos.mpr (G.odd_lt_one f)
  have hg := sub_pos.mpr (G.odd_lt_one g)
  have hl := Real.log_le_log (mul_pos hf hg) (G.even_supermultiplicative hK hh f g)
  rw [Real.log_mul hf.ne' hg.ne'] at hl
  rw [pressure_drop,pressure_drop,pressure_drop,← add_div]
  exact div_le_div_of_nonneg_right (by linarith) (by positivity)

/-- On a symmetric base this reads 3 p_long − 2 p_base ≤ p_F.
No rotational symmetry is required for this three-signature formulation. -/
theorem three_signatures [Nonempty V] (hK : ∀ e, 0 ≤ G.K e) (hh : ∀ v, 0 ≤ G.h v)
    (f g k : Mask E) :
    (G.lift f).pressure + (G.lift g).pressure + (G.lift k).pressure - 2 * G.pressure ≤
      (G.lift (combine (combine f g) k)).pressure := by
  linarith [G.pressure_subadditive hK hh f g,G.pressure_subadditive hK hh (combine f g) k]

/-- The missed-winding statistic is the mass of a genuine event. -/
theorem missed (f g k : Mask E) :
    let U := fun ω => G.Odd f ω ∨ G.Odd g ω ∨ G.Odd k ω
    let T := G.Odd (combine (combine f g) k)
    G.prob U - G.prob T = G.prob (fun ω => U ω ∧ ¬ T ω) := by
  dsimp only
  unfold prob
  rw [← sub_div,← Finset.sum_sub_distrib]
  congr 1
  apply Fintype.sum_congr
  intro ω
  by_cases ht : G.Odd (combine (combine f g) k) ω
  · have hu : G.Odd f ω ∨ G.Odd g ω ∨ G.Odd k ω := by
      rcases G.odd_combine _ _ ω ht with h|h
      · rcases G.odd_combine _ _ ω h with i|j <;> tauto
      · tauto
    simp [ht,hu]
  · simp [ht]

/-! ## The finite inequalities used to construct a winding -/

/-- Probability of a path with a prescribed parity, with no geometric
localization imposed. -/
def pathProb (f : Mask E) (u v : V) (b : Bool) :=
  G.prob (fun ω => G.Walk f ω u v b)

/-- Restrict the open edges to a deterministic patch. -/
def confined (P : Mask E) (u v : V) :=
  G.prob (fun ω => G.Linked (ω ⊓ P) u v)

theorem path_nonneg (hK : ∀ e, 0 ≤ G.K e) (f : Mask E) (u v : V) (b : Bool) :
    0 ≤ G.pathProb f u v b := G.prob_nonneg hK _

theorem path_join (hK : ∀ e, 0 ≤ G.K e) (hh : ∀ v, 0 ≤ G.h v)
    (f : Mask E) (u v w : V) (a b : Bool) :
    G.pathProb f u v a * G.pathProb f v w b ≤ G.pathProb f u w (xor a b) := by
  have h1 : Monotone (fun ω => G.Walk f ω u v a) := fun _ _ h p => p.enlarge h
  have h2 : Monotone (fun ω => G.Walk f ω v w b) := fun _ _ h p => p.enlarge h
  exact (G.increasing_events hK hh h1 h2).trans
    (G.prob_mono hK fun _ h => h.1.join h.2)

variable {G}

omit [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E] in
theorem Walk.relabel {ω : Mask E} {u v : V} {b : Bool} (p : G.Walk (untwisted E) ω u v b)
    (f : Mask E) : ∃ a, G.Walk f ω u v a := by
  induction p with
  | nil => exact ⟨_,.nil _⟩
  | edge e he => exact ⟨_,.edge e he⟩
  | rev _ ih =>
    obtain ⟨_,q⟩ := ih
    exact ⟨_,q.rev⟩
  | join _ _ ih ij =>
    obtain ⟨_,q⟩ := ih
    obtain ⟨_,r⟩ := ij
    exact ⟨_,q.join r⟩

variable (G)

theorem confined_signed (hK : ∀ e, 0 ≤ G.K e) {f P : Mask E} {g : Spin V}
    (hc : G.Cut f P g) (u v : V) :
    G.confined P u v ≤ G.pathProb f u v (xor (g u) (g v)) := by
  apply G.prob_mono hK
  rintro ω ⟨_,p⟩
  obtain ⟨_,q⟩ := p.relabel f
  rw [(q.enlarge (show ω ⊓ P ≤ P from inf_le_right)).cut_value hc]
  exact q.enlarge inf_le_left

/-- A route is built by concatenating any number of steps. Each step
comes with a patch on which the edge signature is a cut. Its traversal
has a known parity. The last index records the product of probabilities
of confined connections, without any separation between the patches. -/
inductive Route (f : Mask E) : V → V → Bool → ℝ → Prop where
  | step (u v : V) (P : Mask E) (g : Spin V) (h : G.Cut f P g) :
      Route f u v (xor (g u) (g v)) (G.confined P u v)
  | join {u v w : V} {a b : Bool} {p q : ℝ} :
      Route f u v a p → Route f v w b q → Route f u w (xor a b) (p*q)

variable {G}

theorem Route.bound (hK : ∀ e, 0 ≤ G.K e) (hh : ∀ v, 0 ≤ G.h v)
    {f : Mask E} {u v : V} {b : Bool} {p : ℝ} (R : G.Route f u v b p) :
    0 ≤ p ∧ p ≤ G.pathProb f u v b := by
  induction R with
  | step u v P g h => exact ⟨G.prob_nonneg hK _,G.confined_signed hK h u v⟩
  | join _ _ ih ij =>
    exact ⟨mul_nonneg ih.1 ij.1,
      (mul_le_mul ih.2 ij.2 ij.1 (G.path_nonneg hK _ _ _ _)).trans
        (G.path_join hK hh _ _ _ _ _ _)⟩

theorem Route.winding (hK : ∀ e, 0 ≤ G.K e) (hh : ∀ v, 0 ≤ G.h v)
    {f : Mask E} {u : V} {p : ℝ} (R : G.Route f u u true p) :
    p ≤ G.prob (G.Odd f) :=
  (R.bound hK hh).2.trans (G.prob_mono hK fun _ h => ⟨u,h⟩)

variable (G)

theorem confined_upper (hK : ∀ e, 0 ≤ G.K e) (P : Mask E) {u v : V} (huv : u ≠ v) :
    G.confined P u v ≤ G.covariance u v / 2 := by
  rw [← G.connection_probability huv]
  exact G.prob_mono hK fun _ => G.linked_mono _ _ inf_le_left

/-- Every edge excluded by P has an endpoint in R, or else lies wholly
outside the region of interest H. Any occupied path from an interior point
that leaves P must reach R. -/
def Boundary (P : Mask E) (H : Spin V) (R : Finset V) : Prop :=
  ∀ e, P e = false → H (G.src e) = true ∨ H (G.dst e) = true →
    G.src e ∈ R ∨ G.dst e ∈ R

/-- The kept edges never cross between the region and its exterior. -/
def Internal (P : Mask E) (H : Spin V) : Prop :=
    ∀ e, P e = true → H (G.src e) = H (G.dst e)

omit [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] in
theorem linked_confined {P ω : Mask E} {H : Spin V} {R : Finset V}
    (hr : G.Boundary P H R) (hi : G.Internal P H) {u v : V}
    (hu : H u = true) (hp : G.Linked ω u v) (hne : ∀ x ∈ R, ¬ G.Linked ω u x) :
    G.Linked (ω ⊓ P) u v := by
  let g := G.component (ω ⊓ P) u
  have hsu : g u = true := by
    have hu' : G.Linked (ω ⊓ P) u u := ⟨_,.nil u⟩
    simp [g,component,hu']
  have li {x : V} (h : g x = true) : G.Linked (ω ⊓ P) u x := by
    simpa [g,component] using h
  have hh : G.Cut (untwisted E) (ω ⊓ P) H := by
    intro e he
    rw [hi e (Bool.le_iff_imp.mp ((inf_le_right : ω ⊓ P ≤ P) e) he)]
    simp [untwisted]
  have loc {x : V} (h : g x = true) : H x = true := by
    obtain ⟨b,p⟩ := li h
    have ht := p.cut_value hh
    have cf : G.Cut (untwisted E) (ω ⊓ P) (fun _ => false) := fun _ _ => rfl
    rw [← p.cut_value cf,hu] at ht
    simpa using ht
  have hc : G.Cut (untwisted E) ω g := by
    intro e he
    have p := Walk.edge (G:=G) (f:=untwisted E) e he
    cases hk : P e
    · have no : ¬ (g (G.src e) = true ∨ g (G.dst e) = true) := by
        intro hg
        have both : G.Linked ω u (G.src e) ∧ G.Linked ω u (G.dst e) := by
          rcases hg with hs|ht
          · obtain ⟨_,q⟩ := G.linked_mono _ _ (inf_le_left : ω ⊓ P ≤ ω) (li hs)
            exact ⟨⟨_,q⟩,⟨_,q.join p⟩⟩
          · obtain ⟨_,q⟩ := G.linked_mono _ _ (inf_le_left : ω ⊓ P ≤ ω) (li ht)
            exact ⟨⟨_,q.join p.rev⟩,⟨_,q⟩⟩
        rcases hr e hk (hg.imp loc loc) with hs|ht
        · exact hne _ hs both.1
        · exact hne _ ht both.2
      have hx := not_or.mp no
      simp [untwisted,hx.1,hx.2]
    · apply G.component_cut (ω ⊓ P) u e
      rw [Pi.inf_apply,he,hk]
      rfl
  obtain ⟨b,p⟩ := hp
  have cf : G.Cut (untwisted E) ω (fun _ => false) := fun _ _ => rfl
  have ht := p.cut_value hc
  rw [← p.cut_value cf,hsu] at ht
  apply li
  simpa using ht

theorem union_bound (hK : ∀ e, 0 ≤ G.K e) {I : Type*} (R : Finset I)
    (A : I → Mask E → Prop) :
    G.prob (fun ω => ∃ i ∈ R, A i ω) ≤ ∑ i ∈ R, G.prob (A i) := by
  induction R using Finset.induction_on with
  | empty => simp [prob]
  | @insert i R hi ih =>
    have h : (fun ω => ∃ j ∈ insert i R, A j ω) =
        (fun ω => A i ω ∨ ∃ j ∈ R, A j ω) := by
      funext ω
      simp
    rw [h,Finset.sum_insert hi,prob_union]
    exact (sub_le_self _ (G.prob_nonneg hK _)).trans (add_le_add le_rfl ih)

/-- Finite free-box comparison. The cost of restricting a connection
to the patch is at most half the sum of covariances to its boundary. -/
theorem confined_lower (hK : ∀ e, 0 ≤ G.K e) {P : Mask E} {H : Spin V} {R : Finset V}
    (hr : G.Boundary P H R) (hi : G.Internal P H) {u v : V} (hu : H u = true)
    (hur : u ∉ R) (huv : u ≠ v) :
    G.covariance u v / 2 - ∑ x ∈ R, G.covariance u x / 2 ≤ G.confined P u v := by
  let A := fun ω => G.Linked (ω ⊓ P) u v
  let B := fun ω => ∃ x ∈ R, G.Linked ω u x
  have h : G.prob (fun ω => G.Linked ω u v) ≤ G.prob (fun ω => A ω ∨ B ω) := by
    apply G.prob_mono hK
    intro ω hp
    by_cases h' : B ω
    · exact .inr h'
    exact .inl (G.linked_confined hr hi hu hp fun x hx k => h' ⟨x,hx,k⟩)
  rw [G.connection_probability huv,prob_union] at h
  have hB : G.prob B ≤ ∑ x ∈ R, G.covariance u x / 2 := by
    refine (G.union_bound hK R (fun x ω => G.Linked ω u x)).trans_eq ?_
    apply Finset.sum_congr rfl
    intro x hx
    exact G.connection_probability (show u ≠ x from fun he => hur (he ▸ hx))
  change _ ≤ G.prob A
  linarith [G.prob_nonneg hK (fun ω => A ω ∧ B ω)]

/-! ## Restricting the two replicas to one disagreement set -/

def disagreement (s : Pair V) : Spin V := fun x => xor (s.1 x) (s.2 x)

omit [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] in
theorem disagreement_switch (g : Spin V) (s : Pair V) :
    disagreement (switch g s) = disagreement s := by
  funext x
  cases hx : g x <;> simp [disagreement,switch,first,hx,Bool.xor_comm]

/-- Restricted partition sum of the two-sheet graph. -/
def restricted (f : Mask E) (D : Spin V) :=
  ∑ s : Pair V, if disagreement s = D then G.coverWeight f s else 0

omit [DecidableEq E] in
theorem restricted_row (D : Spin V) (ω : Mask E) :
    (∑ s : Pair V, if disagreement s = D then G.term (untwisted E) s ω else 0) = G.row D ω := by
  rw [← Equiv.sum_comp (byDis V), Fintype.sum_prod_type]
  have he (x y : Spin V) : disagreement (byDis V (x,y)) = x := by
    funext v
    change xor (y v) (xor (y v) (x v)) = x v
    cases y v <;> cases x v <;> rfl
  simp_rw [he,← Finset.ite_sum_zero]
  rw [Finset.sum_ite_eq' _ D]
  simp only [Finset.mem_univ,↓reduceIte]
  rfl

omit [DecidableEq E] in
theorem restricted_sector (D : Spin V) (f ω : Mask E) :
    (∑ s : Pair V, if disagreement s = D then G.term f s ω else 0) =
    if G.Odd f ω then 0 else G.row D ω := by
  by_cases h : G.Odd f ω
  · simp [h,fun s => G.term_zero s h]
  rw [ite_eq_right h,← G.restricted_row]
  obtain ⟨g,hg⟩ := cut_of_no_odd h
  apply Fintype.sum_equiv (switchEquiv g)
  intro s
  rw [show switchEquiv g s = switch g s from rfl,disagreement_switch,G.term_switch s hg]

theorem restricted_expand (D : Spin V) (f : Mask E) :
    G.restricted f D = ∑ ω, if G.Odd f ω then 0 else G.row D ω := by
  simp_rw [← G.restricted_sector D f]
  rw [Finset.sum_comm]
  unfold restricted
  apply Fintype.sum_congr
  intro s
  by_cases h : disagreement s = D <;> simp [h,G.sum_term]

theorem restricted_base (D : Spin V) :
    G.restricted (untwisted E) D = G.prior D := by
  have hn (ω : Mask E) : ¬ G.Odd (untwisted E) ω :=
    Cut.no_odd (g:=fun _ => false) (fun _ _ => rfl)
  simp [restricted_expand,hn,G.prior_eq]

/-- Even after fixing the disagreement set, the restricted cover ratio
is the conditional probability of the no-odd event. -/
theorem conditional_identity (D : Spin V) (f : Mask E) :
    G.restricted f D / G.restricted (untwisted E) D =
      1 - (∑ ω, if G.Odd f ω then G.row D ω else 0) / G.prior D := by
  rw [G.restricted_base,G.restricted_expand,eq_sub_iff_add_eq,← add_div,
    div_eq_iff (G.prior_pos D).ne',one_mul,← G.prior_eq,← Finset.sum_add_distrib]
  apply Fintype.sum_congr
  intro ω
  by_cases h : G.Odd f ω <;> simp [h]


omit [DecidableEq E] in
/-- Relabeling vertices and edge labels preserves the partition function. -/
theorem relabel_Z {U F : Type*} [Fintype U] [Fintype F] [DecidableEq U]
    (H : Graph U F) (v : V ≃ U) (e : E ≃ F)
    (hs : ∀ i, H.src (e i) = v (G.src i)) (ht : ∀ i, H.dst (e i) = v (G.dst i))
    (hk : ∀ i, H.K (e i) = G.K i) (hh : ∀ x, H.h (v x) = G.h x) :
    G.Z = H.Z := by
  apply Fintype.sum_equiv (v.arrowCongr (Equiv.refl Bool))
  intro s
  have he (x : V) : (v.arrowCongr (Equiv.refl Bool) s) (v x) = s x := by simp
  unfold weight
  congr 1
  · apply Fintype.prod_equiv v
    intro x
    rw [hh,he]
  · apply Fintype.prod_equiv e
    intro i
    rw [hs,ht,hk,he,he]

end Graph

/-! ## Arbitrary periodic lattices and their index-two refinements

Let A be any additive abelian group, in the application ℤ³. The periods
are an additive subgroup Γ. The quotient graph has a directed label
for each positive step at each vertex. Each label counts once in the
Hamiltonian, and walks may traverse it in either direction.
-/

namespace Periodic

variable {A I : Type*} [AddCommGroup A] (Γ : AddSubgroup A)

def proj : A →+ A ⧸ Γ := QuotientAddGroup.mk' Γ

def rep : A ⧸ Γ → A := Function.surjInv (QuotientAddGroup.mk'_surjective Γ)

@[simp] theorem proj_rep (u : A ⧸ Γ) : proj Γ (rep Γ u) = u :=
  Function.surjInv_eq _ _

theorem proj_eq {x y : A} : proj Γ x = proj Γ y ↔ x-y ∈ Γ :=
  QuotientAddGroup.eq_iff_sub_mem

theorem proj_zero {x : A} : proj Γ x = 0 ↔ x ∈ Γ :=
  QuotientAddGroup.eq_zero_iff _

def lattice (d : I → A) (J : I → ℝ) (h : ℝ) : Graph (A ⧸ Γ) ((A ⧸ Γ) × I) where
  src e := e.1
  dst e := e.1 + proj Γ (d e.2)
  K e := J e.2
  h _ := h

/-- A nonzero mod-two character on Γ. Values outside Γ are irrelevant. -/
structure Character where
  bit : A → Bool
  sub : ∀ x ∈ Γ, ∀ y ∈ Γ, bit (x-y) = xor (bit x) (bit y)
  nonzero : ∃ t ∈ Γ, bit t = true

variable {Γ}

namespace Character

variable (c : Character Γ)

theorem zero : c.bit 0 = false := by
  simpa using c.sub 0 Γ.zero_mem 0 Γ.zero_mem

theorem add {x y : A} (hx : x ∈ Γ) (hy : y ∈ Γ) :
    c.bit (x+y) = xor (c.bit x) (c.bit y) := by
  have h := c.sub (x+y) (Γ.add_mem hx hy) x hx
  rw [add_sub_cancel_left] at h
  rw [h]
  cases c.bit (x+y) <;> cases c.bit x <;> rfl

def kernel : AddSubgroup A where
  carrier := {x | x ∈ Γ ∧ c.bit x = false}
  zero_mem' := ⟨Γ.zero_mem,c.zero⟩
  add_mem' := by
    rintro x y ⟨hx,u⟩ ⟨hy,v⟩
    exact ⟨Γ.add_mem hx hy,by rw [c.add hx hy,u,v]; rfl⟩
  neg_mem' := by
    rintro x ⟨hx,u⟩
    refine ⟨Γ.neg_mem hx,?_⟩
    simpa [c.zero,u] using c.sub 0 Γ.zero_mem x hx

def displacement (x : A) := x - rep Γ (proj Γ x)

theorem displacement_mem (x : A) : displacement (Γ:=Γ) x ∈ Γ :=
  (proj_eq Γ).mp (proj_rep _ _).symm

def sheet (x : A) := c.bit (displacement (Γ:=Γ) x)

def code (x : A) := (proj Γ x, c.sheet x)

theorem code_step (x t : A) :
    c.sheet (x+t) = xor (c.sheet x) (c.sheet (rep Γ (proj Γ x) + t)) := by
  unfold sheet
  rw [← c.add (displacement_mem _) (displacement_mem _)]
  congr 1
  unfold displacement
  rw [map_add,map_add,proj_rep]
  abel

theorem period {t : A} (ht : t ∈ Γ) (x : A) :
    c.sheet (x+t) = xor (c.sheet x) (c.bit t) := by
  unfold sheet
  rw [← c.add (displacement_mem _) ht]
  congr 1
  unfold displacement
  rw [map_add,(proj_zero Γ).mpr ht,add_zero]
  abel

theorem code_eq {x y : A} : c.code x = c.code y ↔ proj c.kernel x = proj c.kernel y := by
  rw [proj_eq]
  change (proj Γ x,c.sheet x) = (proj Γ y,c.sheet y) ↔ x-y ∈ Γ ∧ c.bit (x-y) = false
  rw [Prod.mk.injEq,← proj_eq]
  refine and_congr_right fun h => ?_
  have he : displacement (Γ:=Γ) x - displacement (Γ:=Γ) y = x-y := by
    unfold displacement
    rw [h]
    abel
  rw [← he,c.sub _ (displacement_mem _) _ (displacement_mem _)]
  unfold sheet
  cases c.bit (displacement (Γ:=Γ) x) <;> cases c.bit (displacement (Γ:=Γ) y) <;> decide

theorem code_surj : Function.Surjective c.code := by
  rintro ⟨u,b⟩
  have he : c.sheet (rep Γ u) = false := by simp [sheet,displacement,c.zero]
  cases b
  · exact ⟨rep Γ u, by simp [code,he]⟩
  · obtain ⟨t,ht,hb⟩ := c.nonzero
    exact ⟨rep Γ u+t, by simp [code,map_add,(proj_zero Γ).mpr ht,c.period ht,he,hb]⟩

def encoding : A ⧸ c.kernel ≃ (A ⧸ Γ) × Bool :=
  Equiv.ofBijective (fun u => c.code (rep c.kernel u)) (by
    constructor
    · intro u v h
      simpa using c.code_eq.mp h
    · intro v
      obtain ⟨x,rfl⟩ := c.code_surj v
      exact ⟨proj c.kernel x,c.code_eq.mpr (proj_rep _ _)⟩)

theorem encoding_proj (x : A) : c.encoding (proj c.kernel x) = c.code x :=
  c.code_eq.mpr (proj_rep _ _)

def seam (d : I → A) (e : (A ⧸ Γ) × I) := c.sheet (rep Γ e.1 + d e.2)

theorem encoding_step (u : A ⧸ c.kernel) (t : A) :
    c.encoding (u+proj c.kernel t) =
    ((c.encoding u).1 + proj Γ t,
      xor (c.encoding u).2 (c.sheet (rep Γ (c.encoding u).1 + t))) := by
  obtain ⟨x,rfl⟩ := QuotientAddGroup.mk'_surjective c.kernel u
  change c.encoding (proj c.kernel x + _) =
    ((c.encoding (proj c.kernel x)).1 + _,
      xor (c.encoding (proj c.kernel x)).2 (c.sheet (rep Γ (c.encoding (proj c.kernel x)).1 + t)))
  rw [← map_add,encoding_proj,encoding_proj]
  simp only [code,map_add,c.code_step x]

def edgeEncoding (I : Type*) : ((A ⧸ c.kernel) × I) ≃ ((A ⧸ Γ) × I) × Bool where
  toFun e := (((c.encoding e.1).1,e.2),(c.encoding e.1).2)
  invFun e := (c.encoding.symm (e.1.1,e.2),e.1.2)
  left_inv e := by simp
  right_inv e := by simp

theorem volume [Fintype (A ⧸ Γ)] [Fintype (A ⧸ c.kernel)] :
    Fintype.card (A ⧸ c.kernel) = Fintype.card (A ⧸ Γ) * 2 := by
  rw [Fintype.card_congr c.encoding,Fintype.card_prod,Fintype.card_bool]

theorem graph_Z [Fintype (A ⧸ Γ)] [Fintype (A ⧸ c.kernel)] [Fintype I]
    [DecidableEq (A ⧸ Γ)] [DecidableEq (A ⧸ c.kernel)]
    (d : I → A) (J : I → ℝ) (h : ℝ) :
    (lattice c.kernel d J h).Z = ((lattice Γ d J h).lift (c.seam d)).Z := by
  apply Graph.relabel_Z _ _ c.encoding (c.edgeEncoding I)
  · intro e
    rfl
  · intro e
    exact (c.encoding_step e.1 (d e.2)).symm
  · intro e
    rfl
  · intro v
    rfl

theorem graph_pressure [Fintype (A ⧸ Γ)] [Fintype (A ⧸ c.kernel)] [Fintype I]
    [DecidableEq (A ⧸ Γ)] [DecidableEq (A ⧸ c.kernel)]
    (d : I → A) (J : I → ℝ) (h : ℝ) :
    (lattice c.kernel d J h).pressure =
      ((lattice Γ d J h).lift (c.seam d)).pressure := by
  unfold Graph.pressure
  rw [c.graph_Z,c.volume,Fintype.card_prod,Fintype.card_bool]

end Character

variable (Γ)

/-- A lattice path upstairs using only edges open in the quotient sample. -/
inductive Steps (d : I → A) (ω : Mask ((A ⧸ Γ) × I)) : A → A → Prop where
  | nil (x : A) : Steps d ω x x
  | edge (x : A) (i : I) (h : ω (proj Γ x,i) = true) : Steps d ω x (x+d i)
  | rev {x y : A} : Steps d ω x y → Steps d ω y x
  | join {x y z : A} : Steps d ω x y → Steps d ω y z → Steps d ω x z

variable {Γ} {d : I → A} {ω : Mask ((A ⧸ Γ) × I)} {x y : A}

private theorem xor_cancel_left (a b : Bool) : xor a (xor a b) = b := by
  cases a <;> cases b <;> rfl

theorem Steps.project (c : Character Γ) (J : I → ℝ) (h : ℝ) (s : Steps Γ d ω x y) :
    (lattice Γ d J h).Walk (c.seam d) ω (proj Γ x) (proj Γ y) (xor (c.sheet x) (c.sheet y)) := by
  induction s with
  | nil x => rw [Bool.xor_self]; exact .nil _
  | edge x i he =>
    rw [map_add,c.code_step,xor_cancel_left]
    exact .edge (proj Γ x,i) he
  | rev _ ih =>
    rw [Bool.xor_comm]
    exact ih.rev
  | @join x y z _ _ ih ij =>
    have hb : xor (xor (c.sheet x) (c.sheet y)) (xor (c.sheet y) (c.sheet z)) =
        xor (c.sheet x) (c.sheet z) := by
      cases c.sheet x <;> cases c.sheet y <;> cases c.sheet z <;> rfl
    exact hb ▸ ih.join ij

/-- A lift with specified start and a specified parity change. -/
def Follows (c : Character Γ) (d : I → A) (ω : Mask ((A ⧸ Γ) × I))
    (u v : A ⧸ Γ) (b : Bool) :=
  ∀ x, proj Γ x = u → ∃ y, proj Γ y = v ∧ Steps Γ d ω x y ∧ xor (c.sheet x) (c.sheet y) = b

theorem Follows.join {c : Character Γ} {u v w : A ⧸ Γ} {a b : Bool}
    (p : Follows c d ω u v a) (q : Follows c d ω v w b) :
    Follows c d ω u w (xor a b) := by
  intro x hx
  obtain ⟨y,hy,r,hr⟩ := p x hx
  obtain ⟨z,hz,s,hs⟩ := q y hy
  refine ⟨z,hz,r.join s,?_⟩
  rw [← hr,← hs]
  cases c.sheet x <;> cases c.sheet y <;> cases c.sheet z <;> rfl

namespace Character

variable (c : Character Γ)

theorem lift_walk {u v : A ⧸ Γ} {b : Bool} {J : I → ℝ} {h : ℝ}
    (p : (lattice Γ d J h).Walk (c.seam d) ω u v b) :
    Follows c d ω u v b ∧ Follows c d ω v u b := by
  induction p with
  | nil =>
    constructor <;> intro x hx <;> exact ⟨x,hx,.nil _,by simp⟩
  | edge e he =>
    rcases e with ⟨u,i⟩
    constructor
    · intro x hx
      change proj Γ x = u at hx
      refine ⟨x+d i,?_,.edge x i (by rw [hx]; exact he),?_⟩
      · rw [map_add,hx]
        rfl
      · rw [c.code_step,xor_cancel_left,hx]
        rfl
    · intro x hx
      change proj Γ x = u + proj Γ (d i) at hx
      have hy : proj Γ (x-d i) = u := by rw [map_sub,hx,add_sub_cancel_right]
      have hp := Steps.edge (Γ:=Γ) (d:=d) (ω:=ω) (x-d i) i (by rw [hy]; exact he)
      rw [sub_add_cancel] at hp
      refine ⟨x-d i,hy,hp.rev,?_⟩
      have ht := c.code_step (x-d i) (d i)
      rw [sub_add_cancel,hy] at ht
      rw [ht,Bool.xor_comm,xor_cancel_left]
      rfl
  | rev _ ih => exact ih.symm
  | join _ _ ih ij =>
    refine ⟨ih.1.join ij.1,?_⟩
    rw [Bool.xor_comm]
    exact ij.2.join ih.2

/-- The geometric event uses an actual path upstairs and a period of odd
character. It does not mention a graph cut, a sheet assignment or a lift. -/
def Winding (d : I → A) (ω : Mask ((A ⧸ Γ) × I)) : Prop :=
  ∃ x t, t ∈ Γ ∧ c.bit t = true ∧ Steps Γ d ω x (x+t)

theorem winding_iff (d : I → A) (J : I → ℝ) (h : ℝ) (ω : Mask ((A ⧸ Γ) × I)) :
    c.Winding d ω ↔ (lattice Γ d J h).Odd (c.seam d) ω := by
  constructor
  · rintro ⟨x,t,ht,hb,p⟩
    have he := p.project c J h
    rw [map_add,(proj_zero Γ).mpr ht,add_zero,c.period ht,hb,xor_cancel_left] at he
    exact ⟨_,he⟩
  · rintro ⟨u,p⟩
    obtain ⟨y,hy,s,hs⟩ := (c.lift_walk p).1 (rep Γ u) (proj_rep _ _)
    have ht := (proj_eq Γ).mp (hy.trans (proj_rep Γ u).symm)
    refine ⟨rep Γ u,y-rep Γ u,ht,?_,by rwa [add_sub_cancel]⟩
    have he := c.period ht (rep Γ u)
    rw [add_sub_cancel] at he
    rwa [he,xor_cancel_left] at hs

theorem tower [Fintype (A ⧸ Γ)] [Fintype (A ⧸ c.kernel)] [Fintype I]
    [DecidableEq (A ⧸ Γ)] [DecidableEq (A ⧸ c.kernel)] [DecidableEq I]
    (d : I → A) (J : I → ℝ) (h : ℝ) :
    (lattice Γ d J h).pressure - (lattice c.kernel d J h).pressure =
      -Real.log (1 - (lattice Γ d J h).prob (c.Winding d)) / (2 * (Fintype.card (A ⧸ Γ) : ℝ)) := by
  have he : c.Winding d = (lattice Γ d J h).Odd (c.seam d) := by
    funext ω
    exact propext (c.winding_iff d J h ω)
  rw [c.graph_pressure,he,Graph.pressure_drop]

theorem tower_mono [Fintype (A ⧸ Γ)] [Fintype (A ⧸ c.kernel)] [Fintype I]
    [DecidableEq (A ⧸ Γ)] [DecidableEq (A ⧸ c.kernel)] [DecidableEq I]
    (d : I → A) {J : I → ℝ} (h : ℝ) (hJ : ∀ i, 0 ≤ J i) :
    (lattice c.kernel d J h).pressure ≤ (lattice Γ d J h).pressure := by
  rw [c.graph_pressure]
  exact Graph.pressure_mono _ (fun e => hJ e.2) _

theorem tower_strict [Fintype (A ⧸ Γ)] [Fintype (A ⧸ c.kernel)] [Fintype I]
    [DecidableEq (A ⧸ Γ)] [DecidableEq (A ⧸ c.kernel)] [DecidableEq I]
    (d : I → A) {J : I → ℝ} (h : ℝ) (hJ : ∀ i, 0 < J i)
    (connected : ∀ t : A, Steps Γ d (fun _ => true) 0 t) :
    (lattice c.kernel d J h).pressure < (lattice Γ d J h).pressure := by
  rw [c.graph_pressure]
  apply Graph.pressure_strict _ (fun e => hJ e.2)
  apply (c.winding_iff d J h _).mp
  obtain ⟨t,ht,hb⟩ := c.nonzero
  exact ⟨0,t,ht,hb,by simpa using connected t⟩

/-- Pressure comparison between four actual periodic quotients of the same
lattice. The fourth character is the sum of the first three on Γ. -/
theorem quotient_three (a b k : Character Γ)
    [Fintype (A ⧸ Γ)] [Fintype (A ⧸ c.kernel)] [Fintype (A ⧸ a.kernel)]
    [Fintype (A ⧸ b.kernel)] [Fintype (A ⧸ k.kernel)] [Fintype I]
    [DecidableEq (A ⧸ Γ)] [DecidableEq (A ⧸ c.kernel)] [DecidableEq (A ⧸ a.kernel)]
    [DecidableEq (A ⧸ b.kernel)] [DecidableEq (A ⧸ k.kernel)] [DecidableEq I]
    (d : I → A) {J : I → ℝ} {h : ℝ} (hJ : ∀ i, 0 ≤ J i) (hh : 0 ≤ h)
    (hsum : ∀ t ∈ Γ, c.bit t = xor (xor (a.bit t) (b.bit t)) (k.bit t)) :
    (lattice a.kernel d J h).pressure + (lattice b.kernel d J h).pressure +
      (lattice k.kernel d J h).pressure - 2 * (lattice Γ d J h).pressure ≤
      (lattice c.kernel d J h).pressure := by
  have he : c.seam d = Graph.combine (Graph.combine (a.seam d) (b.seam d)) (k.seam d) := by
    funext e
    exact hsum _ (displacement_mem _)
  rw [c.graph_pressure,a.graph_pressure,b.graph_pressure,k.graph_pressure,he]
  exact Graph.three_signatures _ (fun e => hJ e.2) (fun _ => hh) _ _ _

end Character
end Periodic
end IsingCover
#print axioms IsingCover.closed_same
#print axioms IsingCover.switch_edge
#print axioms IsingCover.Graph.no_odd_iff_cut
#print axioms IsingCover.Graph.weight_exp
#print axioms IsingCover.Graph.ordinary_pair
#print axioms IsingCover.Graph.kernel_nonneg
#print axioms IsingCover.Graph.kernel_sum
#print axioms IsingCover.Graph.mass_formula
#print axioms IsingCover.Graph.sum_mass
#print axioms IsingCover.Graph.sector
#print axioms IsingCover.Graph.prob_nonneg
#print axioms IsingCover.Graph.prob_univ
#print axioms IsingCover.Graph.cover_probability
#print axioms IsingCover.Graph.lifted_Z
#print axioms IsingCover.Graph.identity
#print axioms IsingCover.Graph.odd_lt_one
#print axioms IsingCover.Graph.pressure_drop
#print axioms IsingCover.Graph.pressure_mono
#print axioms IsingCover.Graph.pressure_strict
#print axioms IsingCover.Graph.corr_sector
#print axioms IsingCover.Graph.replica_covariance
#print axioms IsingCover.Graph.connection_probability
#print axioms IsingCover.Graph.covariance_nonnegative
#print axioms IsingCover.Family.count_lattice
#print axioms IsingCover.Family.character_nonneg
#print axioms IsingCover.Family.rc_lattice
#print axioms IsingCover.Family.part_rc
#print axioms IsingCover.Family.part_lattice
#print axioms IsingCover.Family.first_inequality
#print axioms IsingCover.Family.part_mono
#print axioms IsingCover.Family.avg_mono
#print axioms IsingCover.Family.avg_assoc
#print axioms IsingCover.Graph.term_split
#print axioms IsingCover.Graph.row_product
#print axioms IsingCover.Graph.prior_lattice
#print axioms IsingCover.Graph.row_avg
#print axioms IsingCover.Graph.sum_prior
#print axioms IsingCover.Graph.association
#print axioms IsingCover.Graph.increasing_events
#print axioms IsingCover.Graph.odd_combine
#print axioms IsingCover.Graph.even_supermultiplicative
#print axioms IsingCover.Graph.pressure_subadditive
#print axioms IsingCover.Graph.three_signatures
#print axioms IsingCover.Graph.missed
#print axioms IsingCover.Graph.path_join
#print axioms IsingCover.Graph.confined_signed
#print axioms IsingCover.Graph.Route.winding
#print axioms IsingCover.Graph.linked_confined
#print axioms IsingCover.Graph.confined_upper
#print axioms IsingCover.Graph.confined_lower
#print axioms IsingCover.Graph.relabel_Z
#print axioms IsingCover.Periodic.Character.code_eq
#print axioms IsingCover.Periodic.Character.encoding_step
#print axioms IsingCover.Periodic.Character.volume
#print axioms IsingCover.Periodic.Character.graph_Z
#print axioms IsingCover.Periodic.Character.graph_pressure
#print axioms IsingCover.Periodic.Steps.project
#print axioms IsingCover.Periodic.Character.lift_walk
#print axioms IsingCover.Periodic.Character.winding_iff
#print axioms IsingCover.Periodic.Character.tower
#print axioms IsingCover.Periodic.Character.tower_mono
#print axioms IsingCover.Graph.restricted_sector
#print axioms IsingCover.Graph.restricted_base
#print axioms IsingCover.Graph.conditional_identity
#print axioms IsingCover.Periodic.Character.tower_strict
#print axioms IsingCover.Periodic.Character.quotient_three
