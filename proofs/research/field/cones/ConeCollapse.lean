import ConeGeometry
import ConeRedirect

/-! Simultaneous slice replacement. Each retained cell is a pair of
faces and one central vertex. The local hypothesis is ordinary path
connectivity of this finite cell in the unweighted lattice. -/
noncomputable section
open Finset IsingCover
open scoped Classical
namespace ConeMass.Chart
variable {V E P : Type} [MetricSpace P] (H : Chart V P) (R : ℝ)

def hits (z v : V) := H.height v ∈ H.band z ∧ dist (H.xy z) (H.xy v) ≤ R
def cell (z v : V) := H.hits R z v ∧ (H.height v = H.height z → v = z)
def erased (I : Finset V) (v : V) := ∃ z ∈ I, H.height v = H.height z
def collapse (I : Finset V) (v : V) := if h : H.erased I v then h.choose else v
def separated (I : Finset V) := ∀ z ∈ I, ∀ u ∈ I, ∀ i ∈ H.band z, i ∈ H.band u → z = u
def filled [Fintype V] (D I : Finset V) : Finset V :=
  univ.filter fun v => (v ∈ D ∧ ¬ H.erased I v) ∨ ∃ z ∈ I, H.cell R z v
def zone [Fintype V] (z : V) : Finset V := univ.filter (H.hits R z)
def touch [Fintype E] (G : Graph V E) (z : V) : Finset E :=
  univ.filter fun e => H.hits R z (G.src e) ∨ H.hits R z (G.dst e)
def join (G : Graph V E) (z : V) (e : E) := H.cell R z (G.src e) ∧ H.cell R z (G.dst e)
def links (G : Graph V E) (x : Mark V E) (I : Finset V) (e : E) :=
  (occupied x.2 e ∧ ¬ H.erased I (G.src e) ∧ ¬ H.erased I (G.dst e)) ∨
    ∃ z ∈ I, H.join R G z e
def connected (G : Graph V E) (z : V) :=
  ∀ v, H.cell R z v → Path G (H.join R G z) v z

variable {H R} {D I : Finset V} {v z : V}

omit [MetricSpace P] in
theorem middle (H : Chart V P) (z : V) : H.height z ∈ H.band z := by simp [band]

omit [MetricSpace P] in
theorem band_mem : H.height v ∈ H.band z ↔ |H.height v - H.height z| ≤ 1 := by
  simp only [band,mem_insert,mem_singleton,abs_le]
  omega

omit [MetricSpace P] in
theorem collapse_height (H : Chart V P) (I : Finset V) (v : V) :
    H.height (H.collapse I v) = H.height v := by
  unfold collapse
  split
  · rename_i h
    exact h.choose_spec.2.symm
  · rfl

omit [MetricSpace P] in
theorem collapse_at (hs : H.separated I) (hz : z ∈ I) (he : H.height v = H.height z) :
    H.collapse I v = z := by
  have h : H.erased I v := ⟨z,hz,he⟩
  rw [collapse,dite_eq_left h]
  exact hs _ h.choose_spec.1 _ hz _ (H.middle _)
    (by rw [←h.choose_spec.2,he]; exact H.middle _)

theorem self_cell (H : Chart V P) (hr : 0 ≤ R) (z : V) : H.cell R z z :=
  ⟨⟨H.middle _,by simpa using hr⟩,fun _ => rfl⟩

structure Choice (H : Chart V P) (R : ℝ) (D I : Finset V) : Prop where
  radius : 0 ≤ R
  spacing : H.separated I
  sites : I ⊆ D
  size : ∀ z ∈ I, H.narrow D R z

namespace Choice
variable (h : H.Choice R D I)
include h

theorem retract (hz : z ∈ I) (hv : v ∈ D) (he : H.height v ∈ H.band z) :
    H.cell R z (H.collapse I v) := by
  by_cases hu : H.erased I v
  · obtain ⟨u,hu,he'⟩ := hu
    have hzu := h.spacing z hz u hu _ he (by rw [he']; exact H.middle _)
    rw [collapse_at h.spacing hu he',←hzu]
    exact H.self_cell h.radius z
  rw [collapse,dite_eq_right hu]
  exact ⟨⟨he,(h.size z hz).2 _ hv he⟩,fun e => (hu ⟨z,hz,e⟩).elim⟩

variable [Fintype V]

theorem maps (hv : v ∈ D) : H.collapse I v ∈ H.filled R D I := by
  simp only [filled,mem_filter,mem_univ,true_and]
  by_cases h₀ : H.erased I v
  · obtain ⟨u,hu,he⟩ := h₀
    exact .inr ⟨u,hu,h.retract hu hv (by rw [he]; exact H.middle _)⟩
  · rw [collapse,dite_eq_right h₀]
    exact .inl ⟨hv,h₀⟩

theorem inner (hz : z ∈ I) (hv : v ∈ H.filled R D I) (he : H.height v ∈ H.band z) :
    H.cell R z v := by
  rcases (mem_filter.mp hv).2 with ⟨hv,h₀⟩|⟨u,hu,hc⟩
  · exact ⟨⟨he,(h.size z hz).2 _ hv he⟩,fun e => (h₀ ⟨z,hz,e⟩).elim⟩
  · exact (h.spacing _ hu _ hz _ hc.1.1 he) ▸ hc

theorem fixed (v : V) (hv : ∀ z ∈ I, ¬ H.hits R z v) :
    v ∈ D ↔ v ∈ H.filled R D I := by
  simp only [filled,mem_filter,mem_univ,true_and]
  constructor
  · intro hu
    refine .inl ⟨hu,?_⟩
    rintro ⟨z,hz,he⟩
    have hh : H.height v ∈ H.band z := by rw [he]; exact H.middle _
    exact hv _ hz ⟨hh,(h.size _ hz).2 _ hu hh⟩
  · rintro (⟨hu,_⟩|⟨z,hz,he⟩)
    · exact hu
    · exact (hv _ hz he.1).elim

theorem change : H.Change D (H.filled R D I) I R := by
  refine ⟨h.size,?_,?_,?_⟩
  · intro z hz
    refine ⟨?_,fun v hv he => (h.inner hz hv he).1.2⟩
    intro u hu
    obtain ⟨v,hv,he⟩ := (h.size _ hz).1 _ hu
    exact ⟨_,h.maps hv,(H.collapse_height I v).trans he⟩
  · intro v hv
    exact h.fixed v (fun z hz he => hv (mem_biUnion.mpr ⟨z,hz,he.1⟩))
  · intro z hz
    refine ⟨?_,fun v hv he => (h.inner hz hv (by rw [he]; exact H.middle _)).2 he⟩
    have hv := h.maps (h.sites hz)
    rwa [collapse_at h.spacing hz rfl] at hv

end Choice
end ConeMass.Chart
#print axioms ConeMass.Chart.Choice.maps
#print axioms ConeMass.Chart.Choice.change
