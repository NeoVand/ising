import ConeMark

/-! Cone geometry in the actual horizontal metric. Only one point of a
horizontal layer can be visible. The two different aperture losses are
both needed when charging output choices to the input. -/
noncomputable section
open Finset
open scoped Classical
namespace ConeMass
variable {V P : Type} [MetricSpace P]

structure Chart (V P : Type) where
  height : V → ℤ
  xy : V → P
  inj : ∀ {u v}, height u = height v → xy u = xy v → u = v

namespace Chart
variable (H : Chart V P)

def dh (z v : V) := |(H.height v:ℝ) - H.height z|
def near (D : Finset V) (B : ℝ) (z : V) :=
  ∀ v ∈ D, H.height v ≠ H.height z → dist (H.xy z) (H.xy v) ≤ B * H.dh z v

def CP (D : Finset V) (B : ℝ) := D.filter fun z =>
  ∀ v ∈ D, dist (H.xy z) (H.xy v) ≤ B * H.dh z v

def band (z : V) : Finset ℤ := {H.height z - 1,H.height z,H.height z + 1}
def layers (A : Finset V) := A.biUnion H.band
def singleton (D : Finset V) (z : V) := z ∈ D ∧ ∀ v ∈ D, H.height v = H.height z → v = z
def narrow (D : Finset V) (R : ℝ) (z : V) :=
  (∀ u ∈ H.band z, ∃ v ∈ D, H.height v = u) ∧
    ∀ v ∈ D, H.height v ∈ H.band z → dist (H.xy z) (H.xy v) ≤ R

def close (D E : Finset V) (r : ℝ) :=
  ∀ v ∈ D, ∃ w ∈ E, H.height w = H.height v ∧ dist (H.xy w) (H.xy v) ≤ r

structure Change (D E A : Finset V) (R : ℝ) : Prop where
  original : ∀ z ∈ A, H.narrow D R z
  modified : ∀ z ∈ A, H.narrow E R z
  fixed : ∀ v, H.height v ∉ H.layers A → (v ∈ D ↔ v ∈ E)
  center : ∀ z ∈ A, H.singleton E z

variable {H} {D E A : Finset V} {z w : V} {B R : ℝ}

theorem singleCP (hz : z ∈ H.CP D B) : H.singleton D z := by
  obtain ⟨ha,hb⟩ := mem_filter.mp hz
  refine ⟨ha,?_⟩
  intro v hv he
  have hl := hb v hv
  simp only [dh,he,sub_self,abs_zero,mul_zero] at hl
  exact H.inj he (dist_eq_zero.mp (le_antisymm hl dist_nonneg)).symm

theorem cp_iff : z ∈ H.CP D B ↔ H.singleton D z ∧ H.near D B z := by
  constructor
  · exact fun hz => ⟨singleCP hz,fun v hv _ => (mem_filter.mp hz).2 v hv⟩
  rintro ⟨⟨hz,hs⟩,hn⟩
  apply mem_filter.mpr
  refine ⟨hz,?_⟩
  intro v hv
  by_cases he : H.height v = H.height z
  · simp [dh,hs v hv he]
  · exact hn v hv he

omit [MetricSpace P] in
theorem layers_le (H : Chart V P) (A : Finset V) :
    (H.layers A).card ≤ 3*A.card := by
  have he (z : V) : (H.band z).card ≤ 3 := by
    unfold band
    exact (card_insert_le _ _).trans (by
      have h := card_insert_le (H.height z) ({H.height z+1} : Finset ℤ)
      simp only [card_singleton] at h
      omega)
  exact card_biUnion_le.trans ((sum_le_sum (fun z _ => he z)).trans_eq (by simp [mul_comm]))

theorem transport (hR : 0 ≤ R)
    (ha : ∀ z ∈ A, H.narrow D R z) (hb : ∀ z ∈ A, H.narrow E R z)
    (hf : ∀ v, H.height v ∉ H.layers A → (v ∈ D ↔ v ∈ E)) :
    H.close D E (2*R) := by
  intro v hv
  by_cases hh : H.height v ∈ H.layers A
  · obtain ⟨u,hu,hv'⟩ := mem_biUnion.mp hh
    obtain ⟨w,hw,he⟩ := (hb u hu).1 _ hv'
    refine ⟨w,hw,he,(dist_triangle_left _ _ (H.xy u)).trans ?_⟩
    linarith only [(ha u hu).2 _ hv hv',(hb u hu).2 _ hw (he.symm ▸ hv')]
  · exact ⟨v,(hf v hh).mp hv,rfl,by simp [hR]⟩

theorem near.transfer (h : H.near D B z) (hc : H.close E D R) (hr : 0 ≤ R) :
    H.near E (B+R) z := by
  intro v hv hn
  obtain ⟨u,hu,he,hd⟩ := hc _ hv
  have hh : 1 ≤ H.dh z v := by
    unfold dh
    exact_mod_cast (show (1:ℤ) ≤ |H.height v-H.height z| by
      have hi := abs_pos.mpr (sub_ne_zero.mpr hn)
      omega)
  have h₀ := h u hu (by rwa [he])
  rw [dh,he] at h₀
  exact (dist_triangle _ (H.xy u) _).trans ((add_le_add h₀ hd).trans (by
    rw [add_mul]
    exact add_le_add le_rfl (le_mul_of_one_le_right hr hh)))

theorem Change.selected (h : H.Change D E A R) (hr : 0 ≤ R)
    (hn : ∀ z ∈ A, H.near D B z) : A ⊆ H.CP E (B+2*R) :=
  fun z hz => cp_iff.mpr ⟨h.center z hz,(hn z hz).transfer
    (transport hr h.modified h.original (fun v hv => (h.fixed v hv).symm)) (by positivity)⟩

theorem Change.count (h : H.Change D E A R) (hr : 0 ≤ R) (B : ℝ) :
    (H.CP E B).card ≤ (H.CP D (B+2*R)).card + 3*A.card := by
  let U := (H.CP E B).filter fun z => H.height z ∈ H.layers A
  have hi : Set.InjOn H.height U := by
    intro z hz w hw he
    exact (singleCP (mem_filter.mp hw).1).2 z
      (singleCP (mem_filter.mp hz).1).1 he
  have hu : U.card ≤ 3*A.card := by
    rw [←card_image_of_injOn hi]
    apply le_trans _ (H.layers_le A)
    apply card_le_card
    intro i he
    obtain ⟨z,hz,rfl⟩ := mem_image.mp he
    exact (mem_filter.mp hz).2
  have hh : H.CP E B ⊆ H.CP D (B+2*R) ∪ U := by
    intro z hz
    by_cases he : H.height z ∈ H.layers A
    · exact mem_union_right _ (mem_filter.mpr ⟨hz,he⟩)
    obtain ⟨hs,hn⟩ := cp_iff.mp hz
    refine mem_union_left _ (cp_iff.mpr ⟨⟨(h.fixed z he).mpr hs.1,?_⟩,
      hn.transfer (transport hr h.original h.modified h.fixed) (by positivity)⟩)
    intro v hv hv'
    exact hs.2 _ ((h.fixed v (by rwa [hv'])).mp hv) hv'
  exact ((card_le_card hh).trans (card_union_le _ _)).trans (Nat.add_le_add_left hu _)

end Chart
end ConeMass
#print axioms ConeMass.Chart.cp_iff
#print axioms ConeMass.Chart.Change.selected
#print axioms ConeMass.Chart.Change.count
