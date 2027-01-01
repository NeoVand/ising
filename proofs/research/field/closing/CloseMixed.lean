import CloseBuffer

/-! Mixed differences of vertex deletion logarithms, uniformly over
all background deletions. Only live bonds incident to the two sets
enter the count, including when applied in arbitrarily large boxes. -/
noncomputable section
namespace FieldGlue.Close
open Finset IsingCover FieldParity.Local Real
open scoped Classical
variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable {G : Graph V E} {S A B : Finset V} {h : ℝ} {d : ℕ}

omit [Fintype V] [DecidableEq V] in
theorem off_union (G : Graph V E) (T U : Finset E) :
    off (off G T) U = off G (T ∪ U) := by
  unfold off onSet
  congr 1
  funext i
  by_cases ht : i ∈ T <;> by_cases hu : i ∈ U <;> simp [ht,hu]

omit [Fintype V] in
theorem touch_union (G : Graph V E) (S A : Finset V) :
    touch G (S ∪ A) = touch G S ∪ touch G A := by
  ext
  simp only [touch,keep_union,mem_union,mem_filter,mem_inter]
  tauto

theorem mixed_live (hk : ∀ i, 0 ≤ G.K i) (hp : 0 ≤ h) (hh : ∀ v, h ≤ G.h v)
    (S : Finset V) (ha : Disjoint A B) (ht : Disjoint (touch G B) (touch G A))
    (hd : ∀ i ∈ touch G B, ∀ j ∈ touch G A, Apart G (foot G i) (foot G j) d) :
    0 ≤ IsingCyclic.mixed (pot G) S A B ∧ IsingCyclic.mixed (pot G) S A B ≤
      (touch G B).card * ((touch G A).card * cost h d) := by
  let L := touch G S
  have hk' : ∀ i, 0 ≤ (off G L).K i := onK G hk _
  obtain ⟨hl,hr⟩ := impact (off G L) hk' hp hh (touch G A) (touch G B) ht
    (fun _ _ => d) (fun i hi j hj => apart_sub G (hd i hi j hj) _)
  simp only [sum_const,nsmul_eq_mul,off_union,← union_assoc] at hl hr
  have hf := sum_union_inter (s₁:=S ∪ A) (s₂:=S ∪ B) (f:=fun v => log (cosh (G.h v)))
  rw [show S ∪ A ∪ (S ∪ B) = S ∪ A ∪ B by ext;simp;tauto,
    show (S ∪ A) ∩ (S ∪ B) = S by
      ext i
      have hm : i ∈ A → i ∉ B := fun h' => disjoint_left.mp ha h'
      simp;tauto] at hf
  simp only [IsingCyclic.mixed,pot_live G,touch_union]
  unfold L at hl hr
  constructor <;> linarith only [hl,hr,hf]

theorem mixed_height (hk : ∀ i, 0 ≤ G.K i) (hp : 0 ≤ h) (hh : ∀ v, h ≤ G.h v)
    (S : Finset V) {p : V → ℤ} (hs : Height G p) (ha : ∀ x ∈ A, p x ≤ 0)
    (hb : ∀ x ∈ B, (d:ℤ)+2 ≤ p x) :
    0 ≤ IsingCyclic.mixed (pot G) S A B ∧ IsingCyclic.mixed (pot G) S A B ≤
      (touch G B).card * ((touch G A).card * cost h d) := by
  have hu (j) (hj : j ∈ touch G A) :
      p (G.src j) ≤ 1 ∧ p (G.dst j) ≤ 1 := by
    obtain ⟨_,hj',hk'⟩ := mem_filter.mp hj
    have ht := hs j hj'
    by_cases hv : G.src j ∈ A
    · have := ha _ hv
      omega
    · have := ha (G.dst j) (by simpa [keep,hv] using hk')
      omega
  refine mixed_live hk hp hh S (disjoint_left.mpr ?_) (disjoint_left.mpr ?_)
    (fun i hi j hj => apart_bonds hs (touch_hi hs hb hi) (hu j hj))
  · intro v hv hw
    have := ha v hv
    have := hb v hw
    omega
  · intro i hi hi'
    obtain ⟨hl,hr⟩ := touch_hi hs hb hi
    obtain ⟨_,_,hk'⟩ := mem_filter.mp hi'
    apply hk'
    refine mem_filter.mpr ⟨mem_univ _,fun h => ?_,fun h => ?_⟩ <;>
      have := ha _ h <;> omega

end FieldGlue.Close
#print axioms FieldGlue.Close.off_union
#print axioms FieldGlue.Close.touch_union
#print axioms FieldGlue.Close.mixed_live
#print axioms FieldGlue.Close.mixed_height

