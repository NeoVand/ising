import OpeningSeam

/-! A short proof of lift connectivity. At a singleton slice all seam
edges have one source. If an invariant labelling of the infinite lift
changed on successive copies of that source, one row of labels would
test the odd flux against a sourceless boundary. -/
noncomputable section
open IsingCover IsingCover.Graph FieldParity Finset
open scoped Classical
namespace Opening

variable {V E : Type*} {G : Graph V E} {b : StateOn E} {f g : Mask E}
  {z : V → ℤ} {s n : ℤ} {p : Spin V} {u v : V} {L : V → ℤ → Bool}

def Invariant (G : Graph V E) (b : StateOn E) (f : Mask E) (L : V → ℤ → Bool) :=
  ∀ e, active b e = true → ∀ t, L (G.src e) t = L (G.dst e) (t + bit (f e))

def Pin (G : Graph V E) (b : StateOn E) (f : Mask E) (v : V) :=
  ∀ e, active b e = true → f e = true → G.src e = v

theorem Invariant.change (hl : Invariant G b f L) (hp : Change G f g p) :
    Invariant G b g (fun x t => L x (t + bit (p x))) := by
  intro e he t
  dsimp only
  rw [hl e he,add_assoc,add_assoc,add_comm (bit (p _)),hp e]

variable [Fintype E]

theorem Invariant.pin_step (hl : Invariant G b f L)
    (hn : signal (meet (odd b) f) ≠ 1) (hc : Closed G b) (hp : Pin G b f v) (k : ℤ) :
    L v (k+1) = L v k := by
  by_contra ne
  have hm : meet (odd b) (jump G (fun x => L x (k+1))) = meet (odd b) f := by
    funext i
    by_cases hi : odd b i = true
    · have ha : active b i = true := by
        have hh : b i = some true := of_decide_eq_true hi
        simp [active,hh]
      cases hf : f i
      · have he : L (G.src i) (k+1) = L (G.dst i) (k+1) := by
          simpa [hf,bit] using hl i ha (k+1)
        simp [meet,jump,hf,he]
      · have he : L v k = L (G.dst i) (k+1) := by
          simpa [hf,bit,hp i ha hf] using hl i ha k
        have ht : xor (L v (k+1)) (L v k) = true := by
          revert ne
          cases L v (k+1) <;> cases L v k <;> simp
        simp [meet,jump,hf,hp i ha hf,← he,ht]
    · simp [meet,hi]
  apply hn
  rw [← hm]
  exact hc _

theorem Invariant.pin_const (hl : Invariant G b f L)
    (hn : signal (meet (odd b) f) ≠ 1) (hc : Closed G b) (hp : Pin G b f v) (k : ℤ) :
    L v k = L v 0 := by
  have he := hl.pin_step hn hc hp
  induction k using Int.induction_on with
  | zero => rfl
  | succ i ih => exact (he _).trans ih
  | pred i ih =>
    have hs := he (-(i:ℤ)-1)
    rw [sub_add_cancel] at hs
    exact hs.symm.trans ih

variable [Fintype V]

theorem Invariant.all (hl : Invariant G b f L)
    (hn : signal (meet (odd b) f) ≠ 1) (hc : Closed G b) (hp : Pin G b f v)
    (hs : Spans G b u) (hv : v ∈ body G b u) (x : V) (hx : x ∈ body G b u) (k : ℤ) :
    L x k = L v 0 := by
  have he : ∀ e, active (inside G (asConfig b) (rep G (asConfig b) u)) e = true →
      L (G.src e) k = L (G.dst e) k := by
    rw [hs.restrict]
    intro e ha
    cases hf : f e
    · simpa [hf,bit] using hl e ha k
    · have h₁ : L v (k-1) = L (G.dst e) k := by
        simpa [hf,bit,hp e ha hf] using hl e ha (k-1)
      rw [hp e ha hf,← h₁,hl.pin_const hn hc hp k,hl.pin_const hn hc hp (k-1)]
  exact (propagate (fun x => L x k) he ((mem_region _).mp hx)
    ((mem_region _).mp hv)).trans (hl.pin_const hn hc hp k)

end Opening
#print axioms Opening.Invariant.change
#print axioms Opening.Invariant.pin_step
#print axioms Opening.Invariant.pin_const
#print axioms Opening.Invariant.all
