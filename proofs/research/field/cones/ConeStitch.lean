import ConeCollapse
import ConeSurgery

/-! Local connectivity of each finite face pair suffices. This is
simultaneous for all selected levels, with no counting of intermediate
components or need for a separate source allocation in each gap. -/
noncomputable section
open Finset IsingCover
open scoped Classical
namespace ConeMass.Chart
variable {V E P : Type} [MetricSpace P] {H : Chart V P} {R : ℝ} {A I : Finset V}
  {G : Graph V E} {x : Mark V E}

def project (H : Chart V P) (D I : Finset V) (v : V) :=
  if v ∈ D then H.collapse I v else v

def Adjacent (H : Chart V P) (G : Graph V E) :=
  ∀ e, |H.height (G.dst e) - H.height (G.src e)| ≤ 1

variable [Fintype E]

theorem local_paths (hc : ∀ z ∈ I, H.connected R G z)
    (z : V) (hz : z ∈ I) (v : V) (hv : H.cell R z v) :
    Path G (fun i => i ∈ I.biUnion (H.touch R G) ∧ H.links R G x I i) v z := by
  apply (hc _ hz v hv).mono
  intro e he
  exact ⟨mem_biUnion.mpr ⟨z,hz,mem_filter.mpr ⟨mem_univ _,.inl he.1.1⟩⟩,.inr ⟨z,hz,he⟩⟩

theorem routing (hg : H.Adjacent G) (hs : H.Choice R x.1 I)
    (hc : ∀ z ∈ I, H.connected R G z) (hv : Valid G A x) :
    Routing G x.2 (I.biUnion (H.touch R G)) (H.links R G x I) (H.project x.1 I) := by
  constructor
  · intro e he ho
    obtain ⟨hu,hw⟩ := hv.contained _ ho
    simp only [project,ite_eq_left hu,ite_eq_left hw]
    by_cases hh : H.erased I (G.src e) ∨ H.erased I (G.dst e)
    · have h₀ : ∃ z ∈ I, H.height (G.src e) ∈ H.band z ∧ H.height (G.dst e) ∈ H.band z := by
        rcases hh with ⟨z,hz,ha⟩|⟨z,hz,ha⟩
        · exact ⟨z,hz,by rw [ha]; exact H.middle _,
            band_mem.mpr (by rw [←ha]; exact hg e)⟩
        · exact ⟨z,hz,band_mem.mpr (by rw [←ha,abs_sub_comm]; exact hg e),
            by rw [ha]; exact H.middle _⟩
      obtain ⟨z,hz,ha,hb⟩ := h₀
      exact (local_paths hc _ hz _ (hs.retract hz hu ha)).trans
        (local_paths hc _ hz _ (hs.retract hz hw hb)).symm
    push Not at hh
    rw [collapse,dite_eq_right hh.1,collapse,dite_eq_right hh.2]
    exact .step _ ⟨he,.inl ⟨ho,hh⟩⟩
  · intro e he
    have hh (z) (hz : z ∈ I) : ¬ H.hits R z (G.src e) ∧ ¬ H.hits R z (G.dst e) := by
      apply not_or.mp
      exact fun h => he (mem_biUnion.mpr ⟨z,hz,mem_filter.mpr ⟨mem_univ _,h⟩⟩)
    have base (v : V) (ha : ∀ z ∈ I, ¬ H.hits R z v) (hd : v ∈ x.1) :
        ¬ H.erased I v := by
      rintro ⟨z,hz,hz'⟩
      have ht : H.height v ∈ H.band z := by rw [hz']; exact H.middle _
      exact ha _ hz ⟨ht,(hs.size _ hz).2 _ hd ht⟩
    have id' (v : V) (ha : ∀ z ∈ I, ¬ H.hits R z v) : H.project x.1 I v = v := by
      unfold project
      split
      · rename_i hd
        exact dite_eq_right (base v ha hd)
      · rfl
    refine ⟨id' _ (fun z hz => (hh z hz).1),id' _ (fun z hz => (hh z hz).2),?_⟩
    constructor
    · rintro (⟨ho,_⟩|⟨z,hz,hn⟩)
      · exact ho
      · exact ((hh z hz).1 hn.1.1).elim
    intro ho
    obtain ⟨ha,hb⟩ := hv.contained _ ho
    exact .inl ⟨ho,base _ (fun z hz => (hh z hz).1) ha,
      base _ (fun z hz => (hh z hz).2) hb⟩

variable [Fintype V] [DecidableEq V]

omit [DecidableEq V] in
theorem filled_cases {D I : Finset V} {v : V} (hv : v ∈ H.filled R D I) :
    (v ∈ D ∧ ¬ H.erased I v) ∨ ∃ z ∈ I, H.cell R z v := (mem_filter.mp hv).2

theorem stitch (hg : H.Adjacent G) (hs : H.Choice R x.1 I)
    (hc : ∀ z ∈ I, H.connected R G z) (hv : Valid G A x)
    (ha : ∀ v ∈ A, ¬ H.erased I v) :
    ∃ y : Mark V E, Valid G A y ∧ H.Change x.1 y.1 I R ∧
      Local G (I.biUnion (H.zone R)) (I.biUnion (H.touch R G)) x y := by
  have hf (v) (hu : v ∈ x.1) : H.project x.1 I v = H.collapse I v := by
    simp [project,hu]
  have h₁ (v) (hu : v ∈ A) : H.project x.1 I v = v := by
    rw [hf _ (hv.marks hu),collapse,dite_eq_right (ha _ hu)]
  have h₂ (v) (hu : v ∈ x.1) : H.project x.1 I v ∈ H.filled R x.1 I := by
    rw [hf v hu]; exact hs.maps hu
  have h₃ (e) (he : H.links R G x I e) :
      G.src e ∈ H.filled R x.1 I ∧ G.dst e ∈ H.filled R x.1 I := by
    simp only [filled,mem_filter,mem_univ,true_and]
    rcases he with ⟨ho,h₁,h₂⟩|⟨z,hz,h⟩
    · exact ⟨.inl ⟨(hv.contained _ ho).1,h₁⟩,.inl ⟨(hv.contained _ ho).2,h₂⟩⟩
    · exact ⟨.inr ⟨z,hz,h.1⟩,.inr ⟨z,hz,h.2⟩⟩
  have h₄ (v) (hu : v ∈ H.filled R x.1 I) :
      ∃ w ∈ x.1, Path G (H.links R G x I) v (H.project x.1 I w) := by
    rcases filled_cases hu with ⟨hu,hh⟩|⟨z,hz,he⟩
    · refine ⟨v,hu,?_⟩
      rw [hf _ hu,collapse,dite_eq_right hh]
      exact .refl _
    · refine ⟨z,hs.sites hz,?_⟩
      rw [hf _ (hs.sites hz),collapse_at hs.spacing hz rfl]
      exact (hc z hz _ he).mono (fun _ ht => .inr ⟨z,hz,ht⟩)
  obtain ⟨d,hd,hm⟩ := hv.replace (routing hg hs hc hv) h₁ h₂ h₃ h₄
  refine ⟨(_,d),hm,hs.change,?_,hd,?_⟩
  · intro v h
    exact hs.fixed v (fun z hz hu => h (mem_biUnion.mpr ⟨z,hz,mem_filter.mpr ⟨mem_univ _,hu⟩⟩))
  · intro e he
    constructor
    · intro hu
      obtain ⟨z,hz,hh⟩ := mem_biUnion.mp hu
      exact he (mem_biUnion.mpr ⟨z,hz,mem_filter.mpr ⟨mem_univ _,.inl (mem_filter.mp hh).2⟩⟩)
    · intro hu
      obtain ⟨z,hz,hh⟩ := mem_biUnion.mp hu
      exact he (mem_biUnion.mpr ⟨z,hz,mem_filter.mpr ⟨mem_univ _,.inr (mem_filter.mp hh).2⟩⟩)

end ConeMass.Chart
#print axioms ConeMass.Chart.routing
#print axioms ConeMass.Chart.stitch
