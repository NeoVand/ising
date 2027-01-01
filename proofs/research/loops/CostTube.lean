import CostGlobal

/-!
# Protrusion follows from missing a two-sided neighborhood

The proof works directly on occupied lattice paths. In particular it
does not assume a topological retraction for a tube around the minimizer.
A set of representatives with separated periodic copies cannot carry a
nonzero winding. We use this both for a ball and for a segment with a
gap at its starting point.
-/

open IsingCover IsingCover.Periodic Metric TopologicalSpace
open scoped Classical
noncomputable section
namespace IsingCost.Deck

variable {A B T J H : Type*} [NormedAddCommGroup A] [AddCommGroup B] [MetricSpace T]
  [AddCommGroup H] {Λ : AddSubgroup A} {Γ : AddSubgroup B} {D : Deck Λ T H}
  {ι : B →+ A} {d : J → B} {σ : Mask ((B ⧸ Γ) × J)} {ε : ℝ}

def Sheets (Λ : AddSubgroup A) (K : Set A) (ε : ℝ) :=
  ∀ x ∈ K, ∀ y ∈ K, ∀ l : Λ, ‖x-y-(l:A)‖ ≤ 3*ε → l = 0

def CloseTo (K : Set A) (ε : ℝ) (x : A) := ∃ z ∈ K, ‖x-z‖ < ε

def InSheet (Λ : AddSubgroup A) (K : Set A) (ε : ℝ) (x : A) :=
  ∃ l : Λ, CloseTo K ε (x-l)

theorem in_sheet (D : Deck Λ T H) {K : Set A} {x : A}
    (h : D.Q.π x ∈ thickening ε (D.Q.π '' K)) : InSheet Λ K ε x := by
  obtain ⟨_,⟨z,hz,rfl⟩,hd⟩ := mem_thickening_iff.mp h
  obtain ⟨l,hl⟩ := D.approx x z _ hd
  exact ⟨l,z,hz,hl⟩

theorem Sheets.unique {K : Set A} (h : Sheets Λ K ε)
    {x y : A} {l l' : Λ} (hx : CloseTo K ε (x-l)) (hy : CloseTo K ε (y-l'))
    (hs : ‖x-y‖ ≤ ε) : l = l' := by
  obtain ⟨u,hu,hxu⟩ := hx
  obtain ⟨v,hv,hyv⟩ := hy
  apply Eq.symm
  apply sub_eq_zero.mp
  apply h u hu v hv
  rw [AddSubgroup.coe_sub,show u-v-((l':A)-l) = ((x-y)+(y-l'-v))-(x-l-u) by abel]
  exact (norm_sub_le _ _).trans (by linarith [norm_add_le (x-y) (y-l'-v)])

theorem Sheets.path {K : Set A} (h : Sheets Λ K ε) 
    (hm : ∀ i, ‖ι (d i)‖ ≤ ε)
    (hv : ∀ x i, σ (proj Γ x,i) = true →
      InSheet Λ K ε (ι x) ∧ InSheet Λ K ε (ι (x+d i)))
    {x y : B} (p : Steps Γ d σ x y) :
    ∀ l : Λ, CloseTo K ε (ι x-l) ↔ CloseTo K ε (ι y-l) := by
  induction p with
  | nil => exact fun _ => Iff.rfl
  | edge x i hx =>
    have hxy : ‖ι x-ι (x+d i)‖ ≤ ε := by simpa [map_add] using hm i
    obtain ⟨⟨u,hu⟩,⟨v,hv⟩⟩ := hv x i hx
    intro l
    constructor
    · exact fun hl => (h.unique hl hv hxy).symm ▸ hv
    · exact fun hl => (h.unique hu hl hxy) ▸ hu
  | rev _ ih => exact fun l => (ih l).symm
  | join _ _ ih ij => exact fun l => (ih l).trans (ij l)

theorem Sheets.closed {K : Set A} (h : Sheets Λ K ε) (he : 0 < ε)
    (hm : ∀ i, ‖ι (d i)‖ ≤ ε)
    (hv : ∀ x i, σ (proj Γ x,i) = true →
      InSheet Λ K ε (ι x) ∧ InSheet Λ K ε (ι (x+d i)))
    {x y : B} (p : Steps Γ d σ x y) (hx : InSheet Λ K ε (ι x))
    {t : Λ} (ht : ι y = ι x + t) : t = 0 := by
  obtain ⟨l,hl⟩ := hx
  have hy := (h.path hm hv p l).mp hl
  have hy' : CloseTo K ε (ι y-(↑(l+t):A)) := by
    rw [ht,AddSubgroup.coe_add,add_sub_add_right_eq_sub]
    exact hl
  exact (add_left_cancel (show l+t = l+0 by
    rw [add_zero]; exact h.unique hy' hy (by simpa using he.le)))

theorem Sheets.trivial {K : Set A} (h : Sheets Λ K ε) (he : 0 < ε)
    (hm : ∀ i, ‖ι (d i)‖ ≤ ε)
    (hv : ∀ x i, σ (proj Γ x,i) = true →
      InSheet Λ K ε (ι x) ∧ InSheet Λ K ε (ι (x+d i)))
    {S : Set T} (hk : ∀ x, D.Q.π x ∈ thickening ε S → InSheet Λ K ε x)
    {t : Λ} (hw : D.Walks ι S ε d σ t) : t = 0 := by
  induction hw with
  | single x y p hx t ht => exact h.closed he hm hv p (hk _ hx) ht
  | join _ _ ih ij => rw [ih,ij,zero_add]

variable {P : Λ → Prop} {S : Set T}

/-- A limiting support with a nonzero residue cannot fit within one
patch whose nearby periodic copies remain disjoint. -/
theorem escapes (hl : D.Limit B J S P) {K : Set A} (h : Sheets Λ K ε)
    (he : 0 < ε) (hs : S ⊆ D.Q.π '' K) : False := by
  obtain ⟨Γ,ι,d,σ,t,hw,hne,_,hm,hv⟩ := hl ε he
  have hk (x : A) (hx : D.Q.π x ∈ thickening ε S) : InSheet Λ K ε x := by
    obtain ⟨y,hy,hh⟩ := mem_thickening_iff.mp hx
    exact D.in_sheet (mem_thickening_iff.mpr ⟨y,hs hy,hh⟩)
  have ht := h.trivial he hm (fun x i h => ⟨hk _ (hv x i h).1,hk _ (hv x i h).2⟩) hk hw
  exact hne (by rw [ht,map_zero])

variable [NormedSpace ℝ A]

/-- Representatives along [x,x+t], with a margin at the base point. -/
def arc (x t : A) (ρ : ℝ) := {u : A | ∃ a ∈ Set.Icc (0:ℝ) 1,
    10*ρ ≤ a*‖t‖ ∧ ‖u-(x+a • t)‖ < 4*ρ}

theorem interval_period (D : Deck Λ T H) {t : Λ} {ρ : ℝ}
    (hr : 0 < ρ) (ht : ‖(t:A)‖+20*ρ < 2*D.m)
    {a b : ℝ} (ha : a ≤ 1) (hb : 10*ρ ≤ b*‖(t:A)‖) (hab : b ≤ a)
    {l : Λ} (hl : ‖(a-b) • (t:A) - l‖ ≤ 9*ρ) : l = 0 := by
  have hl' : ‖(l:A)-(a-b) • (t:A)‖ ≤ 9*ρ := by rwa [norm_sub_rev]
  have h1 := norm_add_le ((l:A)-(a-b) • (t:A)) ((a-b) • (t:A))
  rw [sub_add_cancel,norm_smul,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hab)] at h1
  have hlb : 0 ≤ b := by
    by_contra! hh
    linarith [mul_nonpos_of_nonpos_of_nonneg hh.le (norm_nonneg (t:A))]
  have h2 := norm_add_le ((1-(a-b)) • (t:A)) ((a-b) • (t:A)-l)
  rw [← add_sub_assoc,← add_smul,sub_add_cancel,one_smul,norm_smul,Real.norm_eq_abs,
    abs_of_nonneg (by linarith : 0 ≤ 1-(a-b))] at h2
  have hne : t-l ≠ 0 := by
    intro heq
    rw [← sub_eq_zero.mp heq] at h1 hl'
    linarith [mul_le_mul_of_nonneg_right ha (norm_nonneg (t:A))]
  by_contra hn
  have hg := D.systole (t-l) hne
  rw [AddSubgroup.coe_sub] at hg
  linarith [D.systole l hn]


/-- Distinct translates of the trimmed arc stay separated even after
allowing for nearby points and one lattice step. -/
theorem arc_sheets (D : Deck Λ T H) (x : A) {t : Λ} {ρ : ℝ}
    (hr : 0 < ρ) (ht : ‖(t:A)‖+20*ρ < 2*D.m) :
    Sheets Λ (arc x (t:A) ρ) (ρ/4) := by
  rintro u ⟨a,ha,ha',hu⟩ v ⟨b,hb,hb',hv⟩ l hl
  have hc : ‖(a-b) • (t:A) - l‖ ≤ 9*ρ := by
    rw [sub_smul,show a • (t:A)-b • (t:A)-l =
        ((u-v-(l:A))+(v-(x+b • (t:A))))-(u-(x+a • (t:A))) by abel]
    exact (norm_sub_le _ _).trans (by
      linarith [norm_add_le (u-v-(l:A)) (v-(x+b • (t:A)))])
  rcases le_total b a with h|h
  · exact D.interval_period hr ht ha.2 hb' h hc
  · apply neg_eq_zero.mp
    apply D.interval_period hr ht hb.2 ha' h
    rwa [AddSubgroup.coe_neg,← neg_sub a b,neg_smul,neg_sub_neg,norm_sub_rev]

def loop (D : Deck Λ T H) (x : A) (t : Λ) :=
  (fun z : A => D.Q.π (x+z)) '' segment ℝ (0:A) (t:A)

theorem loop_param (D : Deck Λ T H) (x : A) (t : Λ) {p : T} :
    p ∈ D.loop x t ↔ ∃ a ∈ Set.Icc (0:ℝ) 1, D.Q.π (x+a • (t:A)) = p := by
  simp [loop,segment_eq_image]

theorem rotate (D : Deck Λ T H) (x : A) (t : Λ) {a : ℝ} (ha : a ∈ Set.Icc (0:ℝ) 1) :
    D.loop x t ⊆ D.loop (x+a • (t:A)) t := by
  intro p hp
  obtain ⟨b,hb,rfl⟩ := (D.loop_param _ _).mp hp
  apply (D.loop_param _ _).mpr
  rcases le_total a b with h|h
  · refine ⟨b-a,⟨by linarith,by linarith [ha.1,hb.2]⟩,?_⟩
    rw [sub_smul,add_assoc,add_sub_cancel]
  · refine ⟨b-a+1,⟨by linarith [ha.2,hb.1],by linarith⟩,?_⟩
    rw [add_smul,one_smul,← add_assoc,sub_smul,add_assoc x,add_sub_cancel,
      D.Q.periodic]

theorem arc_cover (D : Deck Λ T H) (x : A) (t : Λ) {ρ : ℝ} (hr : 0 < ρ)
    (hc : S ⊆ thickening (3*ρ) (D.loop x t))
    (hd : ∀ p ∈ S, 14*ρ ≤ dist (D.Q.π x) p) :
    S ⊆ D.Q.π '' arc x (t:A) ρ := by
  intro p hp
  obtain ⟨y,hy,hpy⟩ := mem_thickening_iff.mp (hc hp)
  obtain ⟨a,ha,rfl⟩ := (D.loop_param _ _).mp hy
  have h₁ := D.Q.short (x+a • (t:A)) x
  rw [add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_nonneg ha.1] at h₁
  have h₂ : 10*ρ ≤ a*‖(t:A)‖ := by
    linarith [dist_triangle p (D.Q.π (x+a • (t:A))) (D.Q.π x),hd p hp,
      dist_comm p (D.Q.π x)]
  obtain ⟨u,rfl⟩ := D.onto p
  obtain ⟨l,hl⟩ := D.approx _ _ _ hpy
  refine ⟨u-l,⟨a,ha,h₂,by linarith⟩,?_⟩
  simpa [sub_eq_add_neg] using D.Q.periodic u (-l)

theorem Limit.complete_loop (hl : D.Limit B J S P)
    {ρ : ℝ} (hr : 0 < ρ) {t : Λ} (ht : ‖(t:A)‖+20*ρ < 2*D.m)
    {x : A} (hc : S ⊆ thickening (3*ρ) (D.loop x t)) :
    D.loop x t ⊆ thickening (14*ρ) S := by
  intro p hp
  obtain ⟨a,ha,rfl⟩ := (D.loop_param _ _).mp hp
  rw [mem_thickening_iff]
  by_contra! hn
  apply escapes hl (D.arc_sheets _ hr ht) (by positivity)
  apply D.arc_cover _ _ hr _ hn
  intro y hy
  obtain ⟨q,hq,hd⟩ := mem_thickening_iff.mp (hc hy)
  exact mem_thickening_iff.mpr ⟨q,D.rotate _ _ ha hq,hd⟩


/-- Outside the specified metric neighborhood of every minimizing loop. -/
def Away (D : Deck Λ T H) (S : Set T) (P : Λ → Prop) (L δ : ℝ) :=
  ∀ t, P t → ‖(t:A)‖ = L → ∀ x : A,
    ¬ (S ⊆ thickening δ (D.loop x t) ∧ D.loop x t ⊆ thickening δ S)

theorem Limit.protrudes (hl : D.Limit B J S P)
    {ρ L δ : ℝ} (hr : 0 < ρ) (ht : L+20*ρ < 2*D.m) (hd : 14*ρ ≤ δ)
    (ha : D.Away S P L δ) : Protrudes D.Q S ρ L P := by
  intro t hp he x
  by_contra! hn
  have hh : S ⊆ thickening (3*ρ) (D.loop x t) := by
    intro y hy
    obtain ⟨z,hz,h⟩ := hn y hy
    exact mem_thickening_iff.mpr ⟨_,⟨z,hz,rfl⟩,h⟩
  apply ha t hp he x
  exact ⟨hh.trans (thickening_mono (by linarith) _),
    (hl.complete_loop hr (by linarith) hh).trans (thickening_mono hd _)⟩

theorem away_limit {R S : NonemptyCompacts T} {δ L : ℝ}
    (ha : D.Away (R : Set T) P L δ) (hd : dist R S < δ/2) :
    D.Away (S : Set T) P L (δ/2) := by
  intro t hp he x h
  apply ha t hp he x
  constructor
  · intro p hpr
    obtain ⟨q,hq,hpq⟩ := near_point hd hpr
    obtain ⟨y,hy,hqy⟩ := mem_thickening_iff.mp (h.1 hq)
    exact mem_thickening_iff.mpr ⟨y,hy,by linarith [dist_triangle p q y]⟩
  intro p hpl
  obtain ⟨q,hq,hpq⟩ := mem_thickening_iff.mp (h.2 hpl)
  rw [dist_comm] at hd
  obtain ⟨y,hy,hqy⟩ := near_point hd hq
  exact mem_thickening_iff.mpr ⟨y,hy,by linarith [dist_triangle p q y]⟩

end IsingCost.Deck

#print axioms IsingCost.Deck.Sheets.unique
#print axioms IsingCost.Deck.Sheets.path
#print axioms IsingCost.Deck.Sheets.closed
#print axioms IsingCost.Deck.Sheets.trivial
#print axioms IsingCost.Deck.escapes
#print axioms IsingCost.Deck.interval_period
#print axioms IsingCost.Deck.arc_sheets
#print axioms IsingCost.Deck.rotate
#print axioms IsingCost.Deck.arc_cover
#print axioms IsingCost.Deck.Limit.complete_loop
#print axioms IsingCost.Deck.Limit.protrudes
#print axioms IsingCost.Deck.away_limit
