import ZeroFree
import LocalResults

/-! Carry the uniform free-component estimate to arbitrary finite
samples of two-source patterns. No positivity of the field is needed. -/
noncomputable section
namespace FieldParity.Local.Zero
open IsingCover Finset Real Filter Topology IsingWind.Flat
open scoped Classical
variable {κ h c : ℝ} {x : Cubic}

theorem component_cut {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
    (G : Graph V E) (hk : ∀ i, 0 ≤ G.K i) (hh : ∀ i, 0 ≤ G.h i)
    {M : Finset V} {u : V} (hu : u ∈ M) (s : ℕ) :
    ∀ P : ConeMass.Mark V E → Prop, (∀ z, P z → s ≤ z.1.card) →
    ConeMass.Chart.mass G M P ≤
      (∑ a ∈ univ.filter (rare G M ∅ u s), mass G a) / G.Z^2 := by
  intro P hP
  rw [ConeMass.disintegrate G hu]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  apply sum_le_sum_of_subset_of_nonneg _ (fun z _ _ => mass_nonneg G hk hh z)
  intro z hz
  obtain ⟨⟨hp,hfree,_⟩,hsize⟩ := (mem_filter.mp hz).2
  have hpin : pinned G M ∅ z := by
    have he : signs M ∅ = source M := by ext; simp [signs,source]
    exact ⟨he.symm ▸ hp,by simp [Pass,base_flux,source]⟩
  exact mem_filter.mpr ⟨mem_univ _,hpin,hfree,hP _ hsize⟩

theorem mark_bound {V E I : Type} [Fintype V] [Fintype E] [DecidableEq V]
    (G : Graph V E) (hk : ∀ i, 0 ≤ G.K i) (M : Finset V)
    (P : ConeMass.Mark V E → Prop) (T : Finset I) (g : I → ConeMass.Mark V E)
    (hi : Set.InjOn g ↑T) (hv : ∀ i ∈ T, ConeMass.Valid G M (g i))
    (hp : ∀ i ∈ T, P (g i)) :
    (∑ i ∈ T, ConeMass.weight G (g i)) ≤ ConeMass.Chart.mass G M P := by
  have hs : T.image g ⊆ univ.filter (fun z => ConeMass.Valid G M z ∧ P z) := by
    intro z hz
    obtain ⟨i,hj,rfl⟩ := mem_image.mp hz
    exact mem_filter.mpr ⟨mem_univ _,hv i hj,hp i hj⟩
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg hs (fun z _ _ =>
    ConeMass.weight_nonneg G hk z))
  rw [sum_image hi]

def FiniteTail {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
    (G : Graph V E) (c : ℝ) := ∀ (U W : Finset V) (v : V) (s : ℕ),
    (∑ z ∈ univ.filter (rare G U W v s), mass G z) / G.Z^2 ≤ exp (1-c*s)

theorem finite_size_tail {V E I : Type} [Fintype V] [Fintype E] [DecidableEq V]
    (G : Graph V E) (hk : ∀ i, 0 ≤ G.K i) (hh : ∀ i, 0 ≤ G.h i)
    (hf : FiniteTail G c) (a b : V) (s : ℕ) (T : Finset I) (g : I → ConeMass.Mark V E)
    (hi : Set.InjOn g ↑T) (hv : ∀ i ∈ T, ConeMass.Valid G {a,b} (g i))
    (hs : ∀ i ∈ T, s ≤ (g i).1.card) :
    (∑ i ∈ T, ConeMass.weight G (g i)) ≤
      exp (1-c*s) := by
  let P := fun z : ConeMass.Mark V E => s ≤ z.1.card
  have hm : a ∈ ({a,b}:Finset V) := by simp
  exact (mark_bound G hk {a,b} P T g hi hv hs).trans
    ((component_cut G hk hh hm s P (fun _ hs => hs)).trans (hf {a,b} ∅ a s))

theorem family_size_tail (hk : 0 ≤ κ) (hh : 0 ≤ h) (hx : x ≠ 0)
    (hf : ∀ Λ, FiniteTail (boxNet h (cubicK κ) Λ) c)
    (s : ℕ) (T : Finset (Source x)) (hsz : ∀ i ∈ T, s ≤ i.val.sites.card) :
    (∑ z ∈ T, z.val.weight κ h) ≤ exp (1 - c*s) := by
  have ht := tendsto_finsetSum (s:=T) (fun z _ => z.val.read_limit hk hh)
  apply le_of_tendsto ht
  filter_upwards [eventually_ge_atTop ({x,0} : Finset Cubic),
    eventually_ge_atTop (T.biUnion fun z => z.val.sites)] with Λ hL hF
  have ha : x ∈ Λ := hL (by simp)
  have hb : (0:Cubic) ∈ Λ := hL (by simp)
  let G := boxNet h (cubicK κ) Λ
  let a : Λ := ⟨x,ha⟩
  let b : Λ := ⟨0,hb⟩
  let g := fun z : Source x => z.val.readAt Λ
  have hl (i : Source x) (hi : i ∈ T) : i.val.sites ⊆ Λ :=
    fun _ he => hF (mem_biUnion.mpr ⟨i,hi,he⟩)
  have hi : Set.InjOn g ↑T := fun i hi j hj he =>
    Subtype.ext (i.val.faithful (hl i hi) (hl j hj) he)
  have hk' : ∀ i, 0 ≤ G.K i := fun _ => cubic_pos hk _ _
  have hv : ∀ i ∈ T, ConeMass.Valid G {a,b} (g i) :=
    fun i hj => i.val.read_valid i.property (hl i hj) ha hb hx
  have hs : ∀ i ∈ T, s ≤ (g i).1.card := by
    intro i hj
    exact (hsz i hj).trans_eq (i.val.read_card (hl i hj)).symm
  exact finite_size_tail G hk' (fun _ => hh) (hf Λ) a b s T g hi hv hs

theorem bulk_size_tail (hk : 0 ≤ κ) (hh : 0 ≤ h) (hx : x ≠ 0)
    (hf : ∀ Λ, FiniteTail (boxNet h (cubicK κ) Λ) c)
    (s : ℕ) (S : Finset (Source x)) :
    (∑ z ∈ S with s ≤ z.val.sites.card, z.val.weight κ h) ≤ exp (1 - c*s) :=
  family_size_tail hk hh hx hf s _ (fun _ hi => (mem_filter.mp hi).2)

end FieldParity.Local.Zero
#print axioms FieldParity.Local.Zero.component_cut
#print axioms FieldParity.Local.Zero.bulk_size_tail
