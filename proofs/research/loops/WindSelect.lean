import CostUpper

/-!
# From an actual odd cycle to a winding support

Retain its open component. Each point of the component starts a walk
of the same nonzero displacement, by retracing a path after going
around the cycle. This justifies using the support lemma for the
unrestricted odd event.
-/
open IsingCover IsingCover.Periodic IsingCost IsingTower Filter TopologicalSpace
open scoped Classical
noncomputable section
namespace IsingWind

variable {A B T J H : Type*} [NormedAddCommGroup A] [AddCommGroup B] [MetricSpace T]
  [AddCommGroup H] {Λ : AddSubgroup A} {Γ : AddSubgroup B} {D : Deck Λ T H}
  {ι : B →+ A} {d : J → B} {z : B ⧸ Γ → T} {ω : Mask ((B ⧸ Γ) × J)}
  {x y : B} {P : Λ → Prop}

theorem translate (p : Steps Γ d ω x y) {t : B} (ht : t ∈ Γ) :
    Steps Γ d ω (x+t) (y+t) := by
  induction p with
  | nil => exact .nil _
  | edge x i he =>
    rw [add_right_comm]
    exact .edge _ _ (by rwa [map_add,(proj_zero Γ).mpr ht,add_zero])
  | rev _ ih => exact ih.rev
  | join _ _ ih ij => exact ih.join ij

def component (Γ : AddSubgroup B) (d : J → B) (ω : Mask ((B ⧸ Γ) × J)) (b : B) :
    Mask ((B ⧸ Γ) × J) :=
  fun e => ω e && decide (∃ w, Steps Γ d ω b w ∧ proj Γ w = e.1)

theorem retain (p : Steps Γ d ω x y) {b : B} (hx : Steps Γ d ω b x) :
    Steps Γ d (component Γ d ω b) x y := by
  induction p with
  | nil => exact .nil _
  | edge x i he =>
    refine .edge _ _ ?_
    simp only [component,Bool.and_eq_true,decide_eq_true_eq]
    exact ⟨he,x,hx,rfl⟩
  | rev p ih => exact (ih (hx.join p.rev)).rev
  | join p _ ih ij => exact (ih hx).join (ij (hx.join p))

/-- The period code of any odd lattice displacement has nonzero
residue and belongs to the chosen allowed class. -/
def Matches (D : Deck Λ T H) (ι : B →+ A) (c : Character Γ) (P : Λ → Prop) :=
  ∀ t ∈ Γ, c.bit t = true → ∃ l : Λ, ι t = l ∧ D.χ l ≠ 0 ∧
    ∀ u, D.χ u = D.χ l → P u

theorem selection [Fintype (B ⧸ Γ)] (hz : ∀ x, z (proj Γ x) = D.Q.π (ι x))
    {c : Character Γ} (hm : Matches D ι c P) (hw : c.Winding d ω) :
    ∃ R : NonemptyCompacts T, D.Selected ι d P ω R := by
  obtain ⟨x,t,ht,hb,p⟩ := hw
  obtain ⟨l,hl,hne,hp⟩ := hm t ht hb
  let S : Set T := {q | ∃ w, Steps Γ d ω x w ∧ D.Q.π (ι w) = q}
  have hs : S.Finite := by
    apply (Set.finite_range z).subset
    rintro _ ⟨w,_,rfl⟩
    exact ⟨_,hz w⟩
  have hx : D.Q.π (ι x) ∈ S := ⟨x,.nil _,rfl⟩
  let R : NonemptyCompacts T := ⟨⟨S,hs.isCompact⟩,_,hx⟩
  let σ := component Γ d ω x
  have hu : σ ≤ ω := by
    intro e
    apply Bool.le_iff_imp.mpr
    simp only [σ,component,Bool.and_eq_true]
    exact And.left
  have pq : Steps Γ d σ x (x+t) := retain p (.nil _)
  refine ⟨R,σ,hu,l,.single x (x+t) pq hx l (by rw [map_add,hl]),hne,hp,?_,?_⟩
  · intro b i h
    simp only [σ,component,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨he,w,hw,heq⟩ := h
    change proj Γ w = proj Γ b at heq
    have hs' : Steps Γ d ω w (w+d i) := .edge _ _ (by rwa [heq])
    exact ⟨⟨w,hw,by rw [← hz,← hz,heq]⟩,
      ⟨w+d i,hw.join hs',by rw [← hz,← hz,map_add,map_add,heq]⟩⟩
  · intro q hq
    obtain ⟨w,hw,hq⟩ := hq
    have hw' : Steps Γ d σ x w := retain hw (.nil _)
    refine ⟨w,w+t,l,?_,hq,(hw'.rev.join pq).join (translate hw' ht),by rw [map_add,hl]⟩
    intro he
    exact hne (by rw [he,map_zero])

section Sequence

variable {Γ : ℕ → AddSubgroup B} (M : Mesh D Γ d) (K : J → ℝ) (h : ℝ)
  [∀ n, Fintype (B ⧸ Γ n)] [Fintype J] [∀ n, DecidableEq (B ⧸ Γ n)] [DecidableEq J]
  [CompactSpace T] [Fintype H]

def probability (Γ : ℕ → AddSubgroup B) [∀ n, Fintype (B ⧸ Γ n)]
    [∀ n, DecidableEq (B ⧸ Γ n)] (d : J → B) (K : J → ℝ) (h : ℝ)
    (c : ∀ n, Character (Γ n)) (n : ℕ) :=
  (Mesh.graphs Γ d K h n).prob ((c n).Winding d)

theorem upper {a b L : ℝ} {c : ∀ n, Character (Γ n)}
    (hi : Analytic (Mesh.graphs Γ d K h) M.z a)
    (hc : ∀ᶠ n in atTop, Matches D (M.ι n) (c n) P)
    {k : ℕ} (hk : Fintype.card H ≤ 2^k) (hm : ∀ t, P t → L ≤ ‖(t:A)‖) (hb : b < L) :
    ∀ᶠ n in atTop, probability Γ d K h c n ≤ scale b n := by
  filter_upwards [M.upper K h hi hk hm hb,hc,hi.ferromagnetic] with n hn he hK
  refine le_trans ((Mesh.graphs Γ d K h n).prob_mono hK ?_) hn
  intro ω hw
  obtain ⟨R,hR⟩ := selection (M.cohere n) he hw
  exact ⟨R,hR,trivial⟩

end Sequence
end IsingWind

#print axioms IsingWind.translate
#print axioms IsingWind.retain
#print axioms IsingWind.selection
#print axioms IsingWind.upper
