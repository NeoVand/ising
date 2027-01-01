import ConeBox

/-! Uniform edit budget in any finite rectangular lattice. -/
noncomputable section
open Finset IsingCover
open scoped Classical
namespace ConeMass
variable {V E : Type} {H : Chart V (ℤ × ℤ)} {G : Graph V E}

def index3 (H : Chart V (ℤ × ℤ)) (v : V) := (H.height v,H.xy v)
theorem index3_inj (H : Chart V (ℤ × ℤ)) : Function.Injective (index3 H) := by
  intro u v h
  exact H.inj (congrArg Prod.fst h) (congrArg Prod.snd h)

def span3 (R : ℕ) (c : ℤ) : Finset ℤ := Icc (c - R - 2) (c + R + 2)
def cage (R : ℕ) (H : Chart V (ℤ × ℤ)) (z : V) :=
  span3 R (H.height z) ×ˢ (span3 R (H.xy z).1 ×ˢ span3 R (H.xy z).2)
def budget (R : ℕ) := (2*R+5)^3 + (2*R+5)^3 * (2*R+5)^3

theorem card_cage (R : ℕ) (H : Chart V (ℤ × ℤ)) (z : V) :
    (cage R H z).card = (2*R+5)^3 := by
  have hs (c : ℤ) : (span3 R c).card = 2*R+5 := by
    rw [span3,Int.card_Icc]
    omega
  simp only [cage,card_product,hs]
  ring

theorem inside {R : ℕ} {z v w : V} (hv : H.hits R z v)
    (hh : |H.height v-H.height w| ≤ 1) (hd : dist (H.xy v) (H.xy w) ≤ 1) :
    index3 H w ∈ cage R H z := by
  have h := Chart.band_mem.mp hv.1
  have hh' : dist (H.xy z) (H.xy w) ≤ (R:ℝ)+1 :=
    (dist_triangle _ _ _).trans (add_le_add hv.2 hd)
  rw [Prod.dist_eq,Int.dist_eq',Int.dist_eq',max_le_iff] at hh'
  have ha : |(H.xy z).1-(H.xy w).1| ≤ (R:ℤ)+1 ∧
      |(H.xy z).2-(H.xy w).2| ≤ (R:ℤ)+1 := by exact_mod_cast hh'
  simp only [index3,cage,span3,mem_product,mem_Icc]
  simp only [abs_le] at h hh ha
  omega

theorem Box.cost [Fintype V] [Fintype E] (hb : Box H G) (R : ℕ) (z : V) :
    (H.zone R z).card + (H.touch R G z).card ≤ budget R := by
  have he (v) (hv : H.hits R z v) := inside hv (w:=v) (by simp) (by simp)
  unfold budget
  rw [←card_cage R H z]
  apply Nat.add_le_add
  · rw [←card_image_of_injective _ (index3_inj H)]
    apply card_le_card
    intro p hp
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hp
    exact he v (mem_filter.mp hv).2
  let idx := fun e => (index3 H (G.src e),index3 H (G.dst e))
  have hi : Function.Injective idx := by
    intro e f eq
    apply hb.simple
    exact Prod.ext (index3_inj H (congrArg Prod.fst eq)) (index3_inj H (congrArg Prod.snd eq))
  rw [←card_product,←card_image_of_injective _ hi]
  apply card_le_card
  intro p hp
  obtain ⟨e,he',rfl⟩ := mem_image.mp hp
  apply mem_product.mpr
  rcases (mem_filter.mp he').2 with hv|hv
  · exact ⟨he _ hv,inside hv (by rw [abs_sub_comm];exact hb.height e) (hb.lip e)⟩
  exact ⟨inside hv (hb.height e) (by rw [dist_comm];exact hb.lip e),he _ hv⟩

end ConeMass
#print axioms ConeMass.card_cage
#print axioms ConeMass.Box.cost
