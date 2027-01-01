import OpeningChart
import OpeningRecord

/-! Deterministic opening lemma and its weighted consequence. A narrow
but irregular input can be charged only to outputs with few cone points.
Exponential and polynomial bookkeeping is separate. -/
noncomputable section
open IsingCover IsingCover.Graph FieldParity Finset
open scoped Classical
namespace Opening

variable {V E X : Type*} [Fintype V] [NormedAddCommGroup X] [NormedSpace ℝ X]

structure Regular (G : Graph V E) (b : StateOn E) (u : V) (f : Mask E) (p : V → X)
    (z : V → ℤ) (w : X) (d : E → X) (n : ℤ) (r γ B : ℝ) (k cap : ℕ) : Prop where
  shift : ‖w‖ ≤ r
  size : (body G b u).card ≤ cap
  coherent : Coherent G b f p w d
  injective : Function.Injective (point p z w n)
  connected : LiftConnected G b f u
  tube : Tube p z w n γ (body G b u)
  cone_count : k ≤ (Lasting p z w n B (body G b u)).card

structure Scales (n s : ℤ) (r γ B : ℝ) (k : ℕ) : Prop where
  margin : 0 < s
  enough : 5*r ≤ (s:ℝ)
  tilt : r ≤ (n:ℝ)
  radius : 3*r ≤ γ
  short : 5*r+1 < (n:ℝ)/2
  slope : 1 ≤ B
  positive : 0 < k

variable {G : Graph V E} {f h g : Mask E} {u v : V} {b : StateOn E}
  {p : V → X} {z : V → ℤ} {w : X} {d : E → X} {P : AddSubgroup X}
  {n s : ℤ} {B r γ : ℝ} {k cap : ℕ} {C : Finset V}
  [Fintype E]

theorem open_regular (hs : Scales n s r γ B k) (hz : Levels G z n f)
    (hp : Chart p z) (hx : Modulo G b f p w d P n)
    (hn : Narrow p w r (body G b u)) (hm : (body G b u).card ≤ cap)
    (hb : Spans G b u) (hc : Closed G b) (ho : signal (meet (odd b) f) ≠ 1)
    (hf : Faces G (sites h) z n)
    (hd : body G b u ⊆ C) (hg : Hull G (sites h) (body G b u) C)
    (ha : k + 2*s.toNat ≤ (tips p z B C).card) :
    Regular G b u f p z w d n r γ B k cap := by
  have hl := lost (B := B) (C := C) hp hz.1 hs.margin.le
  have he : k ≤ (core p z n s B C).card := by omega
  have hi := core_old (p := p) (B := B) hf hg hs.margin
  obtain ⟨x,hx'⟩ := card_pos.mp (hs.positive.trans_le he)
  have hu : Singleton (body G b u) z x :=
    ⟨hi hx',fun y hy => ((in_core.mp hx').1.unique hp).2 y (hd hy)⟩
  have hw := hn.persist hz.1 hs.enough hs.tilt hs.slope hd hi
  exact ⟨hn.1,hm,hx.lift hb hn hs.short,hp.injective hz.1 w,hz.connect hb hc ho hu,
    hn.tube hz.1 hs.radius,he.trans (card_le_card hw)⟩

def Agrees (b : StateOn E) (f g : Mask E) :=
  ∀ e, active b e = true → f e = g e

omit [Fintype E] in
theorem Agrees.mask (h : Agrees b f g) :
    meet (odd b) f = meet (odd b) g := by
  funext e
  by_cases he : b e = some true
  · simp [meet,h e (by simp [active,he])]
  · simp [meet,odd,he]

variable [DecidableEq V] {I : Finset (StateOn E)} {τ σ : Finset V → ℝ} {D L κ : ℝ}

/-- Here g records just the occupied seam bonds. The whole axial seam
is f. The lower bound on cone count is imposed only on the outputs. -/
theorem Record.exception (H : Record G I g h u v) (hk : 0 < κ)
    {blocked : Mask E} (hh : Separate blocked h)
    (hv : ∀ b ∈ I, ∀ e, blocked e = true → g e = false → b e = none)
    (ht : ∀ b ∈ I, Exterior τ σ D L (body G b u))
    (hs : Scales n s r γ B k) (hz : Levels G z n f) (hp : Chart p z)
    (hf : Faces G (sites h) z n)
    (hag : ∀ b ∈ I, Agrees b f g)
    (hx : ∀ b ∈ I, Modulo G b f p w d P n)
    (hn : ∀ b ∈ I, Narrow p w r (body G b u))
    (hm : ∀ b ∈ I, (body G b u).card ≤ cap)
    (hi : ∀ b ∈ I, ¬Regular G b u f p z w d n r γ B k cap) :
    (∑ b ∈ I, weight G κ τ u b) ≤
      price κ^(sites g).card * D^2 * (4 * price κ * L^2)^(sites h).card *
      ∑ a ∈ target G u v blocked (fun C => (tips p z B C).card < k + 2*s.toNat), weight G κ σ u a := by
  apply H.bound hk hh hv ht
  intro b hb C hd hg
  by_contra! ha
  have ho := H.flux b hb
  rw [← (hag b hb).mask] at ho
  exact hi b hb (open_regular hs hz hp (hx b hb) (hn b hb) (hm b hb) (H.spans b hb)
    (H.closed b hb) ho hf hd hg ha)

end Opening
#print axioms Opening.open_regular
#print axioms Opening.Agrees.mask
#print axioms Opening.Record.exception
