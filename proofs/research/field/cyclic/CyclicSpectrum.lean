import CyclicEndpoint

/-! Insert the marked-ring estimate at both depths and in both
rectangular traces, using exactly the physical number of sites. -/
noncomputable section
namespace IsingCyclic
open IsingBand WindingBand Filter

variable {κ h m δ C θ d g b : ℝ} {k B n t : ℕ} [NeZero n]
variable {p : Pole.Law} {F : ∀ n, Dispersion n}

def Square (κ h m δ C : ℝ) (k : ℕ) (p : Pole.Law) (n t : ℕ) [NeZero n] : Prop :=
  ∀ w : Mom n, Nonempty (Packet p m t (n^2*t) (representative w)
    (deficit κ h t w) (Pole.error m δ C k n t))

theorem Square.cut (H : Square κ h m δ C k p n t)
    (hp : Pole.Positive p) (hs : SubLaw p) : Pole.Cut κ h m δ C k p n t := by
  intro w
  obtain ⟨u⟩ := H w
  have he := u.compare hp hs
  exact le_trans (le_of_eq (by unfold prediction Pole.amplitude;push_cast;ring_nf)) he

structure Boxes (κ h m δ C : ℝ) (k : ℕ) (p : Pole.Law) (n : ℕ) [NeZero n] : Prop where
  single : Square κ h m δ C k p n n
  long : Square κ h m δ C k p n (2*n)
  first : Nonempty (Packet p m n (2*n^3) (representative (0:Mom n))
    (FieldTower.flux (2*(n:ℝ)^3) (FieldTower.first κ h n) (FieldTower.second κ h n))
    (Pole.error m δ C k n n))
  second : Nonempty (Packet p m n (4*n^3) (representative (0:Mom n))
    (FieldTower.flux (4*(n:ℝ)^3) (FieldTower.second κ h n) (FieldTower.base κ h (2*n)))
    (Pole.error m δ C k n n))

theorem Boxes.cuts (H : Boxes κ h m δ C k p n)
    (hp : Pole.Positive p) (hs : SubLaw p) : Pole.Cuts κ h m δ C k p n := by
  refine ⟨H.single.cut hp hs,H.long.cut hp hs,?_,?_⟩
  · obtain ⟨u⟩ := H.first
    exact le_trans (le_of_eq (by unfold prediction Pole.amplitude;push_cast;ring_nf)) (u.compare hp hs)
  · obtain ⟨u⟩ := H.second
    exact le_trans (le_of_eq (by unfold prediction Pole.amplitude;push_cast;ring_nf)) (u.compare hp hs)

omit [NeZero n] in
theorem spectrum_of_boxes (hκ : 0 < κ) (hmd : m ≤ d) (hdg : d < g) (hgb : g < b)
    (hb : b < 2*m) (hβ : b < m+δ) (H : Pole.Renewal m δ C θ k B p) (hs : SubLaw p)
    (hD : ∀ᶠ n in atTop, ∀ [NeZero n], Pole.GridData m δ C p (F n))
    (hbox : ∀ᶠ n in atTop, ∀ [NeZero n], Boxes κ h m δ C k p n) :
    ∃ (s : ∀ n, Spectrum n) (l : ℕ → ℝ), ∀ᶠ n : ℕ in atTop, ∀ [NeZero n],
      Result κ h m b d g (F n) (l n) (s n) := by
  apply Pole.spectrum_of_renewal hκ hmd hdg hgb hb hβ H hD
  filter_upwards [hbox] with n hn
  intro _
  exact Boxes.cuts hn H.law hs

end IsingCyclic
#print axioms IsingCyclic.Square.cut
#print axioms IsingCyclic.Boxes.cuts
#print axioms IsingCyclic.spectrum_of_boxes

