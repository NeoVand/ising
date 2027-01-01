import LocalPattern
import LocalVisibility
import ConePhysical
noncomputable section
namespace FieldParity.Local
open IsingCover Finset Real Filter Topology IsingWind.Flat TilePressure
open WindingBand SpinOverlap
open scoped Classical
open IsingBand IsingCyclic

theorem finite_domination {V E I : Type} [Fintype V] [Fintype E] [Fintype I] [DecidableEq V]
    (G : Graph V E) (hk : ∀ e, 0 ≤ G.K e) {a b : V} (hm : a ≠ b)
    (g : I → ConeMass.Mark V E) (hg : Function.Injective g)
    (hv : ∀ i, ConeMass.Valid G {a,b} (g i)) :
    ∑ i, ConeMass.weight G (g i) ≤ G.covariance a b := by
  have he : ConeMass.Chart.total G {a,b} = G.covariance a b := by
    rw [ConeMass.physical G hm]
    exact spin_cov G b a
  have hs : univ.image g ⊆ univ.filter (ConeMass.Valid G {a,b}) := by
    intro z hz
    obtain ⟨i,_,rfl⟩ := mem_image.mp hz
    exact mem_filter.mpr ⟨mem_univ _,hv i⟩
  rw [← he,ConeMass.Chart.total,← sum_image hg.injOn]
  exact sum_le_sum_of_subset_of_nonneg hs (fun z _ _ => ConeMass.weight_nonneg G hk z)

/-- Every finite family of distinct connected two-source patterns
contributes at most the corresponding bulk covariance. -/
theorem dominated {κ h : ℝ} (hk : 0 ≤ κ) (hh : 0 ≤ h) {x y : Cubic} (hne : x ≠ y)
    {I : Type} [Fintype I] {f : I → Pattern} (hi : Function.Injective f)
    (hv : ∀ i, (f i).legal x y) : (∑ i, (f i).weight κ h) ≤ C h (cubicK κ) x y := by
  have ht := tendsto_finsetSum (s:=univ) (fun i _ => (f i).read_limit hk hh)
  apply le_of_tendsto_of_tendsto ht (limit_C h _ hh (cubic_pos hk) x y)
  filter_upwards [eventually_ge_atTop ({x,y} : Finset Cubic),
    eventually_ge_atTop (univ.biUnion fun i => (f i).sites)] with Λ hL hF
  have hx : x ∈ Λ := hL (by simp)
  have hy : y ∈ Λ := hL (by simp)
  have hl (i : I) : (f i).sites ⊆ Λ :=
    fun _ he => hF (mem_biUnion.mpr ⟨i,mem_univ _,he⟩)
  let G := boxNet h (cubicK κ) Λ
  let a : Λ := ⟨x,hx⟩
  let b : Λ := ⟨y,hy⟩
  have hm : a ≠ b := fun h' => hne (congrArg Subtype.val h')
  let g := fun i => (f i).readAt Λ
  have hg : Function.Injective g :=
    fun i j hij => hi ((f i).faithful (hl i) (hl j) hij)
  rw [same_box h _ hx hy]
  exact finite_domination G (fun _ => cubic_pos hk _ _) hm g hg
    (fun i => (f i).read_valid (hv i) (hl i) hx hy hne)

/-- The atlas uses the actual Hamiltonian weight for each open word,
including every allowed internal parity assignment. -/
structure Witnesses (p : Pole.Law) (κ h m : ℝ) (t : ℕ) (u : Offset) where
  I : Type
  fi : Fintype I
  A : Type
  G : I → Batch t
  B : Book A p
  chart : Atlas G B u
  J : (i : I) → (G i).X → Type
  fj : ∀ i y, Fintype (J i y)
  pattern : (Σ i, Σ y, J i y) → Pattern
  inject : Function.Injective pattern
  valid : ∀ w, (pattern w).legal (point t u) 0
  exact_weight : ∀ i y, openWord (G i).P y * rate m t =
    ∑ j, (pattern ⟨i,y,j⟩).weight κ h

attribute [instance] Witnesses.fi Witnesses.fj

theorem witnesses_open {κ h m : ℝ} (hk : 0 ≤ κ) (hh : 0 ≤ h) {p : Pole.Law}
    (W : ∀ t, 0 < t → ∀ u, Nonempty (Witnesses p κ h m t u)) :
    HasOpen p κ h m := by
  intro t ht u
  obtain ⟨w⟩ := W t ht u
  refine ⟨⟨w.I,w.fi,w.A,w.G,w.B,w.chart,?_⟩⟩
  have he : point t u ≠ 0 := by
    intro hzero
    have := congrFun hzero 0
    simp [point] at this
    omega
  have hu := dominated hk hh he w.inject w.valid
  simpa only [Fintype.sum_sigma,openBatch,sum_mul,w.exact_weight,corr] using hu

end FieldParity.Local
#print axioms FieldParity.Local.finite_domination
#print axioms FieldParity.Local.dominated
#print axioms FieldParity.Local.witnesses_open
