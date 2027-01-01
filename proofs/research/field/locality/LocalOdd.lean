import LocalTail
import ColorGauge
noncomputable section
namespace FieldParity.Local
open IsingCover IsingCover.Graph Finset Real
open scoped Classical
variable {V E : Type*} (G : Graph V E) (a : Config V E)
variable [Fintype V] [Fintype E] [DecidableEq V]

def odd (f : Mask E) : Finset V :=
  univ.filter fun r => Roots G a r ∧ flux G a f (mark G a r) ≠ 1

theorem mem_odd (f : Mask E) (r : V) :
    r ∈ odd G a f ↔ Roots G a r ∧ flux G a f (mark G a r) ≠ 1 := by
  simp [odd]

theorem odd_iff (f : Mask E) : OddFlux G a f ↔ (odd G a f).Nonempty := by
  rw [odd_component]
  constructor
  · rintro ⟨r,hr,hf⟩
    refine ⟨r,(mem_odd _ _ _ _).mpr ⟨⟨?_,hr⟩,hf⟩⟩
    by_contra hn
    have he (v : V) : rep G a v ≠ r := by
      intro hc
      exact hn (hc ▸ rep_rep G a v)
    apply hf
    apply prod_eq_one
    rintro (v|e) _ <;> simp [mark,he,left,phase,ε]
  · rintro ⟨r,hr⟩
    obtain ⟨h,hf⟩ := (mem_odd _ _ _ _).mp hr
    exact ⟨r,h.2,hf⟩

theorem odd_size {f : Mask E} {n : ℕ} (hl : FieldColor.Local G f n)
    (ha : FieldParity.Empty G a) {x : V} (hx : rep G a x ∈ odd G a f) :
    n ≤ (block G a x).card := by
  obtain ⟨hr,hf⟩ := (mem_odd _ _ _ _).mp hx
  exact le_of_not_gt (fun h => hf (FieldColor.neutral G a hl ha ⟨_,hr⟩ h))

theorem keep_odd {x r : V} (f : Mask E) (hr : r ∈ odd G a f)
    (hne : rep G a x ≠ r) {T : Finset V} (hT : T ⊆ block G a x) :
    r ∈ odd G (fill a T) f := by
  obtain ⟨⟨hr',hf⟩,hh⟩ := (mem_odd _ _ _ _).mp hr
  apply (mem_odd _ _ _ _).mpr
  refine ⟨⟨hr',?_⟩,?_⟩
  · intro v hv
    have hv' : v ∉ T := fun hc => hne (((mem_block _ _ _ _).mp (hT hc)).symm.trans hv)
    simp [fill,hv',hf v hv]
  · have he : flux G (fill a T) f (mark G (fill a T) r) = flux G a f (mark G a r) := by
      apply prod_congr rfl
      rintro (v|e) _
      · simp [twist,phase,ε]
      · rfl
    rwa [he]

theorem count_sites {f : Mask E} {n : ℕ} (hl : FieldColor.Local G f n)
    (ha : FieldParity.Empty G a) (S : Finset V) (hS : S ⊆ odd G a f) :
    (n:ℝ) * S.card ≤ ∑ x : V, if rep G a x ∈ S then (1:ℝ) else 0 := by
  have h (r : V) (hr : r ∈ S) : n ≤ (univ.filter fun v => rep G a v = r).card := by
    have ho := hS hr
    have hu := ((mem_odd _ _ _ _).mp ho).1.1
    simpa only [block,hu] using odd_size G a hl ha (x:=r) (by rwa [hu])
  calc
    _ = ∑ _ ∈ S, (n:ℝ) := by simp [mul_comm]
    _ ≤ ∑ r ∈ S, ∑ x : V, if rep G a x = r then (1:ℝ) else 0 := by
      apply sum_le_sum
      intro r hr
      rw [sum_boole]
      exact_mod_cast h r hr
    _ = _ := by rw [sum_comm]; simp

variable [DecidableEq E]
def selected (f : Mask E) (r : V) (b : Config V E) :=
  FieldParity.Empty G b ∧ r ∈ odd G b f

def other (f : Mask E) (r x : V) (b : Config V E) :=
  selected G f r b ∧ rep G b x ∈ (odd G b f).erase r

theorem charge_other (hK : ∀ i, 0 ≤ G.K i) {h : ℝ} (hp : 0 ≤ h) (hh : ∀ v, h ≤ G.h v)
    {f : Mask E} {n : ℕ} (hl : FieldColor.Local G f n) (r x : V) :
    (1 + cosh (2*h)^n) * ∑ b ∈ univ.filter
      (other G f r x), mass G b ≤
      2 * ∑ b ∈ univ.filter (selected G f r), mass G b := by
  refine charging G hK (fun i => hp.trans (hh i)) x (other G f r x) (selected G f r) _ ?_ ?_ ?_
  · intro b hb
    exact ((mem_odd _ _ _ _).mp (mem_erase.mp hb.2).2).1.2
  · intro b hb
    exact product_floor G b hp hh x (odd_size G b hl hb.1.1 (mem_erase.mp hb.2).2)
  · rintro b ⟨⟨hb,hr⟩,hx⟩ T hT
    obtain ⟨hne,ho⟩ := mem_erase.mp hx
    refine ⟨?_,keep_odd G b f hr hne hT⟩
    intro u
    rw [boundary_fill G b x ((mem_odd _ _ _ _).mp ho).1.2 T hT]
    exact hb u

end FieldParity.Local
#print axioms FieldParity.Local.odd_iff
#print axioms FieldParity.Local.odd_size
#print axioms FieldParity.Local.keep_odd
#print axioms FieldParity.Local.count_sites
#print axioms FieldParity.Local.charge_other
