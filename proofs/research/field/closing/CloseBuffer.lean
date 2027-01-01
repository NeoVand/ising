import CloseDetach

/-! Height separation on the vertices gives separation of the actual
bonds. One step is charged at each end. -/
noncomputable section
namespace FieldGlue.Close
open Finset IsingCover FieldParity.Local IsingWind.Flat
open scoped Classical
variable {V W E : Type} [Fintype V] [Fintype W] [Fintype E]
variable [DecidableEq V] [DecidableEq E] [DecidableEq W]
variable {G : Graph V E} {e : W ↪ V} {k : W → W → ℝ} {h : ℝ}
variable {p : V → ℤ} {D : Finset V} {d : ℕ} {i : E}

omit [Fintype V] in
theorem touch_hi (hs : Height G p) (hd : ∀ v ∈ D, (d:ℤ) + 2 ≤ p v)
    (hi : i ∈ touch G D) :
    (d:ℤ)+1 ≤ p (G.src i) ∧ (d:ℤ)+1 ≤ p (G.dst i) := by
  obtain ⟨_,hk,hk'⟩ := mem_filter.mp hi
  have ht := hs i hk
  by_cases hu : G.src i ∈ D
  · have := hd _ hu; omega
  · have := hd (G.dst i) (by simpa [keep,hu] using hk')
    omega

omit [Fintype V] [DecidableEq E] [DecidableEq W] in
theorem wall_lo (hs : Height G p) (hz : ∀ v, v ∉ Set.range e → p v = 0)
    (hi : i ∈ wall G e) : p (G.src i) ≤ 1 ∧ p (G.dst i) ≤ 1 := by
  obtain ⟨_,hk,hk'⟩ := mem_filter.mp hi
  have ht := hs i hk
  by_cases hu : G.src i ∈ Set.range e
  · have := hz (G.dst i) (fun hv => hk' (iff_of_true hu hv))
    omega
  · have := hz _ hu
    omega

omit [Fintype V] [Fintype E] [DecidableEq E] in
theorem apart_bonds (hs : Height G p) {i j : E}
    (hi : (d:ℤ)+1 ≤ p (G.src i) ∧ (d:ℤ)+1 ≤ p (G.dst i))
    (hj : p (G.src j) ≤ 1 ∧ p (G.dst j) ≤ 1) :
    Apart G (foot G i) (foot G j) d := by
  intro u hu v hv
  refine ⟨p,hs,?_⟩
  unfold foot at hu hv
  split at hu
  · contradiction
  split at hv
  · contradiction
  simp only [mem_insert,mem_singleton] at hu hv
  rcases hu with rfl|rfl <;> rcases hv with rfl|rfl <;> omega

theorem Patch.buffer (P : Patch G e k) (hk : ∀ i, 0 ≤ G.K i)
    (hp : 0 ≤ h) (hh : ∀ v, G.h v = h)
    {A : Finset W} (hs : Height G p) (hz : ∀ v, v ∉ Set.range e → p v = 0)
    (hd : ∀ u ∈ A, (d:ℤ) + 2 ≤ p (e u)) :
    0 ≤ pot (net h k) A - pot G (A.map e) ∧
    pot (net h k) A - pot G (A.map e) ≤
      (touch G (A.map e)).card * ((wall G e).card * cost h d) := by
  have hh' (v) (hv : v ∈ A.map e) : (d:ℤ)+2 ≤ p v := by
    obtain ⟨u,hu,rfl⟩ := mem_map.mp hv
    exact hd u hu
  refine P.estimate hk hp hh A (disjoint_left.mpr ?_) ?_
  · intro i hi hi'
    have hh₁ := (touch_hi hs hh' hi).1
    have hh₂ := (touch_hi hs hh' hi).2
    have hn := (mem_filter.mp hi').2.2
    apply hn
    refine iff_of_true ?_ ?_
    · by_contra h'
      have := hz _ h'
      omega
    · by_contra h'
      have := hz _ h'
      omega
  · intro i hi j hj
    exact apart_bonds hs (touch_hi hs hh' hi) (wall_lo hs hz hj)

def Lip (q : Cubic → ℤ) := ∀ u v, (∃ j, v = u + TilePressure.axis j) →
    q u ≤ q v + 1 ∧ q v ≤ q u + 1

theorem lifted_height {q : Cubic → ℤ} (hs : Lip q) (Λ : Finset Cubic) (κ h : ℝ) :
    Height (boxNet h (cubicK κ) Λ) (fun v => q v.val) := by
  intro i hi
  exact hs i.1.val i.2.val (by
    by_contra h'
    exact hi (by change cubicK κ i.1.val i.2.val = _; simp [cubicK,h']))

structure Buffer (D Λ : Finset Cubic) (d : ℕ) where
  q : Cubic → ℤ
  lip : Lip q
  zero : ∀ u, u ∉ Λ → q u = 0
  high : ∀ u ∈ D, (d:ℤ)+2 ≤ q u

theorem Buffer.subset {D Λ : Finset Cubic} (B : Buffer D Λ d) : D ⊆ Λ := by
  intro u hu
  by_contra h
  have := B.zero _ h
  have := B.high _ hu
  omega

end FieldGlue.Close
#print axioms FieldGlue.Close.touch_hi
#print axioms FieldGlue.Close.wall_lo
#print axioms FieldGlue.Close.apart_bonds
#print axioms FieldGlue.Close.Patch.buffer
#print axioms FieldGlue.Close.lifted_height
#print axioms FieldGlue.Close.Buffer.subset

