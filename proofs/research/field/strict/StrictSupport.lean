import StrictRate

/-! Retain the union of all winding components, including components
with trivial residue. A pair of parity marks can be routed in one
component or in two different components. -/
open IsingCover IsingCover.Periodic IsingCost IsingWind TopologicalSpace
open scoped Classical
noncomputable section
namespace DiagonalStrict

variable {A B T J H : Type*} [NormedAddCommGroup A] [AddCommGroup B] [MetricSpace T]
  [AddCommGroup H] {Λ : AddSubgroup A} {Γ : AddSubgroup B} {D : Deck Λ T H}
  {ι : B →+ A} {d : J → B} {ω : Mask ((B ⧸ Γ) × J)} {x y : B}

def Loops (ι : B →+ A) (d : J → B) (ω : Mask ((B ⧸ Γ) × J)) (x : B) :=
  ∃ t ∈ Γ, ι t ≠ 0 ∧ Steps Γ d ω x (x+t)

theorem Loops.follow (h : Loops ι d ω x) (p : Steps Γ d ω x y) : Loops ι d ω y := by
  obtain ⟨t,ht,hn,q⟩ := h
  exact ⟨t,ht,hn,(p.rev.join q).join (translate p ht)⟩

def active (ι : B →+ A) (d : J → B) (ω : Mask ((B ⧸ Γ) × J)) :
    Mask ((B ⧸ Γ) × J) :=
  fun e => ω e && decide (∃ x, Loops ι d ω x ∧ proj Γ x = e.1)

theorem Loops.retain (h : Loops ι d ω x) (p : Steps Γ d ω x y) :
    Steps Γ d (active ι d ω) x y := by
  induction p with
  | nil => exact .nil _
  | edge x i he =>
    refine .edge _ _ ?_
    simp only [active,Bool.and_eq_true,decide_eq_true_eq]
    exact ⟨he,x,h,rfl⟩
  | rev p ih => exact (ih (h.follow p.rev)).rev
  | join p _ ih ij => exact (ih h).join (ij (h.follow p))

def support (D : Deck Λ T H) (ι : B →+ A) (d : J → B)
    (ω : Mask ((B ⧸ Γ) × J)) : Set T :=
  {p | ∃ x, Loops ι d ω x ∧ D.Q.π (ι x) = p}

theorem select_all [Fintype (B ⧸ Γ)] {z : B ⧸ Γ → T}
    (hz : ∀ x, z (proj Γ x) = D.Q.π (ι x)) (hper : ∀ u ∈ Γ, ι u ∈ Λ) {t : Λ} {P : Λ → Prop}
    (hw : D.Marked ι (support D ι d ω) d (active ι d ω) t)
    (hn : D.χ t ≠ 0) (hp : ∀ u, D.χ u = D.χ t → P u) :
    ∃ R : NonemptyCompacts T, D.Selected ι d P ω R ∧ (R : Set T) = support D ι d ω := by
  let S := support D ι d ω
  have hs : S.Finite := by
    apply (Set.finite_range z).subset
    rintro _ ⟨w,_,rfl⟩
    exact ⟨_,hz w⟩
  have hne : S.Nonempty := by
    suffices ∀ l : Λ, D.Marked ι S d (active ι d ω) l → S.Nonempty from this t hw
    intro l hl
    induction hl with
    | single _ _ _ hx => exact ⟨_,hx⟩
    | join _ _ ih _ => exact ih
  let R : NonemptyCompacts T := ⟨⟨S,hs.isCompact⟩,hne⟩
  have hu : active ι d ω ≤ ω := fun e =>
    Bool.le_iff_imp.mpr fun h => by simp only [active,Bool.and_eq_true] at h; exact h.1
  refine ⟨R,⟨_,hu,t,hw,hn,hp,?_,?_⟩,rfl⟩
  · intro b i h
    simp only [active,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨he,w,hw,heq⟩ := h
    change proj Γ w = proj Γ b at heq
    have hp : Steps Γ d ω w (w+d i) := .edge _ _ (by rwa [heq])
    exact ⟨⟨w,hw,by rw [← hz,← hz,heq]⟩,
      ⟨w+d i,hw.follow hp,by rw [← hz,← hz,map_add,map_add,heq]⟩⟩
  · rintro _ ⟨w,hw,rfl⟩
    obtain ⟨u,hu,hn,p⟩ := show Loops ι d ω w from hw
    have ht : ι u ∈ Λ := hper u hu
    exact ⟨w,w+u,⟨_,ht⟩,fun he => hn (congrArg Subtype.val he),rfl,
      Loops.retain ⟨u,hu,hn,p⟩ p,map_add _ _ _⟩

variable [IsClosed (Λ : Set A)]
open IsingWind.Flat
def duo (X : Cell Λ) (c b : Character Λ) :
    Deck Λ (A ⧸ Λ) (ZMod 2 × ZMod 2) where
  Q := quotient Λ
  onto := QuotientAddGroup.mk'_surjective Λ
  approx := IsingWind.Flat.approx
  m := X.m
  pos := X.pos
  systole := X.systole
  χ := (binary c).prod (binary b)
  twice t := Prod.ext ((deck X c).twice t) ((deck X b).twice t)

variable {Δ : AddSubgroup B} [NormedSpace ℝ A] (F : Embedding Δ Λ) (X : Cell Λ)
    (c b : Character Λ) {n : ℕ}

def dualMesh [Fintype J] (d : J → B) :
    Mesh (duo X c b) (family Δ) d where
  ι := scaled F.φ
  z := (mesh F X c d).z
  cohere := (mesh F X c d).cohere
  small := (mesh F X c d).small

theorem dual_selection [Fintype J] [Fintype (B ⧸ family Δ n)]
    {ω : Mask ((B ⧸ family Δ n) × J)}
    (hc : (pull F c n).Winding d ω) (hb : (pull F b n).Winding d ω) :
    ∃ R : NonemptyCompacts (A ⧸ Λ),
      (duo X c b).Selected (scaled F.φ n) d
        (fun t => c.bit t = true ∧ b.bit t = true) ω R ∧
      (R : Set (A ⧸ Λ)) = support (duo X c b) (scaled F.φ n) d ω := by
  let D := duo X c b
  let ι := scaled F.φ n
  let W := D.Marked ι (support D ι d ω) d (active ι d ω)
  have hm (a : Character Λ) (ha : (pull F a n).Winding d ω) :
      ∃ t : Λ, W t ∧ a.bit t = true := by
    obtain ⟨x,u,hu,hb,p⟩ := ha
    have hn : ι u ≠ 0 := by
      intro he
      change a.bit (ι u) = true at hb
      rw [he,a.zero] at hb
      contradiction
    have hx : Loops ι d ω x := ⟨u,hu,hn,p⟩
    refine ⟨⟨ι u,F.period hu⟩,?_,hb⟩
    unfold W
    have hh : D.Q.π (ι x) ∈ support D ι d ω := ⟨x,hx,rfl⟩
    exact .single x (x+u) (hx.retain p) hh _ (map_add _ _ _)
  obtain ⟨t,ht,htc⟩ := hm c hc
  obtain ⟨u,hu,hub⟩ := hm b hb
  have hh : ∃ l : Λ, W l ∧ c.bit l = true ∧ b.bit l = true := by
    by_cases htb : b.bit t = true
    · exact ⟨t,ht,htc,htb⟩
    by_cases huc : c.bit u = true
    · exact ⟨u,hu,huc,hub⟩
    exact ⟨t+u,.join ht hu,by simp [c.add t.2 u.2,htc,huc],
      by simp [b.add t.2 u.2,htb,hub]⟩
  obtain ⟨l,hl,hlc,hlb⟩ := hh
  have hn := (binary_ne c l).mpr hlc
  refine select_all ((dualMesh F X c b d).cohere n) (fun _ => F.period) hl
    (fun he => hn (congrArg Prod.fst he)) ?_
  intro a he
  exact ⟨(binary_ne c _).mp ((show binary c a = binary c l from congrArg Prod.fst he).trans_ne hn),
    (binary_ne b _).mp ((show binary b a = binary b l from congrArg Prod.snd he).trans_ne
      ((binary_ne b _).mpr hlb))⟩

end DiagonalStrict
#print axioms DiagonalStrict.select_all
#print axioms DiagonalStrict.dual_selection
