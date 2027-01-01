import ConeWindows

/-! Connected components in an open-closed slab after the two cut
levels. A wide central triple forces another long piece, no matter
which component was selected to pay for the crossing. -/
noncomputable section
open Finset IsingCover
open scoped Classical
namespace ConeMass
variable {V E : Type} {H : Chart V (ℤ × ℤ)} {G : Graph V E}
  {a b u v w : V} {k l A : ℕ} {x : Mark V E} {p q t : ℤ}

structure Slab (V : Type) where
  chart : Chart V (ℤ × ℤ)
  lo : ℤ
  hi : ℤ

namespace Slab
variable (I : Slab V) (G : Graph V E) (x : Mark V E)
def within (v : V) := I.lo < I.chart.height v ∧ I.chart.height v ≤ I.hi
def link (e : E) := occupied x.2 e ∧ I.within (G.src e) ∧ I.within (G.dst e)
def part (v : V) := x.1.filter (fun w => Path G (I.link G x) v w)
def port (D : Finset V) := ∃ e, occupied x.2 e ∧
  ((G.src e ∈ D ∧ ¬I.within (G.dst e)) ∨ (G.dst e ∈ D ∧ ¬I.within (G.src e)))
def body := x.1.filter I.within

variable {I G x}

theorem self (hv : v ∈ x.1) : v ∈ I.part G x v := mem_filter.mpr ⟨hv,.refl _⟩

theorem sub (hv : I.within v) : I.part G x v ⊆ I.body x := by
  intro w hw
  obtain ⟨h₁,h₂⟩ := mem_filter.mp hw
  exact mem_filter.mpr ⟨h₁,(h₂.iff I.within (fun _ h => iff_of_true h.2.1 h.2.2)).mp hv⟩

theorem join (hu : u ∈ I.part G x v) (hw : w ∈ I.part G x v) :
    Path G (I.link G x) u w :=
  (mem_filter.mp hu).2.symm.trans (mem_filter.mp hw).2

theorem separate (hu₀ : u ∈ x.1) (hu : u ∉ I.part G x v) :
    Disjoint (I.part G x u) (I.part G x v) := by
  rw [disjoint_left]
  intro w h₁ h₂
  obtain ⟨_,p⟩ := mem_filter.mp h₁
  exact hu (mem_filter.mpr ⟨hu₀,(mem_filter.mp h₂).2.trans p.symm⟩)

variable [Fintype E] {M : Finset V}
theorem exits (hx : Valid G M x) (ha : a ∈ M) (ho : ¬ I.within a)
    (hv : v ∈ x.1) (hi : I.within v) : I.port G x (I.part G x v) := by
  by_contra hn
  have h := hx.connected v hv a (hx.marks ha)
  have hh := h.iff (fun u => u ∈ I.part G x v) (by
    intro e he
    obtain ⟨hs,ht⟩ := hx.contained e he
    constructor
    · intro hu
      have h₁ := (mem_filter.mp (sub hi hu)).2
      have h₂ : I.within (G.dst e) := by
        by_contra h
        exact hn ⟨e,he,.inl ⟨hu,h⟩⟩
      exact mem_filter.mpr ⟨ht,(mem_filter.mp hu).2.trans (.step e ⟨he,h₁,h₂⟩)⟩
    intro hu
    have h₂ := (mem_filter.mp (sub hi hu)).2
    have h₁ : I.within (G.src e) := by
      by_contra h
      exact hn ⟨e,he,.inr ⟨hu,h⟩⟩
    exact mem_filter.mpr ⟨hs,(mem_filter.mp hu).2.trans (Path.step e ⟨he,h₁,h₂⟩).symm⟩)
  exact ho (mem_filter.mp (sub hi (hh.mp (self hv)))).2

theorem diameter (hx : Valid G M x) (f : V → ℤ)
    (h1 : ∀ e, |f (G.src e)-f (G.dst e)| ≤ 1)
    (hu : u ∈ I.part G x v) (hw : w ∈ I.part G x v) :
    |f u-f w| < ((I.part G x v).card:ℤ) := by
  let D := I.part G x v
  have aux (i j : V) (hi : i ∈ D) (hj : j ∈ D) :
      f j - f i < (D.card:ℤ) := by
    have he : Icc (f i) (f j) ⊆ D.image f := by
      intro t ht
      obtain ⟨ha,hb⟩ := mem_Icc.mp ht
      by_contra hn
      have hne (y) (hy : y ∈ D) : f y ≠ t := fun h => hn (mem_image.mpr ⟨y,hy,h⟩)
      have hiff := (join hi hj).iff (fun y => Path G (I.link G x) v y ∧ f y < t) (by
        intro e he
        have hstep := abs_le.mp (h1 e)
        by_cases hl : Path G (I.link G x) v (G.src e)
        · have h₁ := hne _ (mem_filter.mpr ⟨(hx.contained e he.1).1,hl⟩)
          have h₂ := hne _ (mem_filter.mpr ⟨(hx.contained e he.1).2,hl.trans (.step e he)⟩)
          have hq := hl.trans (.step e he)
          simp only [hl,hq,true_and]
          omega
        have hr : ¬ Path G (I.link G x) v (G.dst e) := fun h => hl (h.trans (Path.step e he).symm)
        simp only [hl,hr,false_and])
      have hp := (mem_filter.mp hi).2
      simp only [hp,true_and] at hiff
      have := hne _ hi
      omega
    have hh := (card_le_card he).trans card_image_le
    rw [Int.card_Icc] at hh
    omega
  change |f u-f w| < (D.card:ℤ)
  exact abs_lt.mpr ⟨by have := aux u w hu hw; omega,aux w u hw hu⟩


theorem manhattan (p q : ℤ × ℤ) : transverse p q ≤ (dist₁ p q : ℝ) := by
  rw [transverse,Int.dist_eq',Int.dist_eq',dist₁,Int.cast_add,Real.sqrt_le_iff]
  constructor
  · positivity
  have ha : (0:ℝ) ≤ (↑|p.1-q.1| : ℝ) := by positivity
  have hb : (0:ℝ) ≤ (↑|p.2-q.2| : ℝ) := by positivity
  nlinarith [mul_nonneg ha hb]

theorem step (p q r : ℤ × ℤ) : |dist₁ p q-dist₁ p r| ≤ dist₁ q r := by
  have tri (a b c : ℤ) : |a-b| ≤ |a-c| + |c-b| := by
    simpa only [sub_add_sub_cancel] using abs_add_le (a-c) (c-b)
  have x₁ := tri p.1 q.1 r.1
  have x₂ := tri p.2 q.2 r.2
  have y₁ := tri p.1 r.1 q.1
  have y₂ := tri p.2 r.2 q.2
  rw [abs_sub_comm r.1] at x₁
  rw [abs_sub_comm r.2] at x₂
  rw [abs_le]
  unfold dist₁
  omega

theorem width (hb : Box I.chart G) (hx : Valid G M x)
    (hu : u ∈ I.part G x v) (hw : w ∈ I.part G x v) :
    transverse (I.chart.xy u) (I.chart.xy w) < ((I.part G x v).card:ℝ) := by
  apply (manhattan _ _).trans_lt
  have hs (e) : |dist₁ (I.chart.xy u) (I.chart.xy (G.src e)) -
      dist₁ (I.chart.xy u) (I.chart.xy (G.dst e))| ≤ 1 :=
    (step _ _ _).trans ((le_add_of_nonneg_left (abs_nonneg _)).trans_eq (hb.adjacent e))
  have he := diameter hx (fun i => dist₁ (I.chart.xy u) (I.chart.xy i)) hs hw hu
  rw [show dist₁ (I.chart.xy u) (I.chart.xy u) = 0 by simp [dist₁],sub_zero,
    abs_of_nonneg (d₁_nonnegative _ _)] at he
  exact_mod_cast he

theorem other (hb : Box I.chart G) (hx : Valid G M x) (ha : a ∈ M) (ho : ¬ I.within a)
    (hl : 2 ≤ l) (hp : I.lo ≤ t-2*l) (hq : t+2*l ≤ I.hi)
    (hs : (I.body x).card ≤ A) (hf : ¬ thin I.chart A x.1 t)
    (v : V) (hv : I.within v) :
    ∃ w ∈ I.body x, Disjoint (I.part G x w) (I.part G x v) ∧
      I.port G x (I.part G x w) ∧ l ≤ (I.part G x w).card := by
  have hd : ∃ w ∈ x.1, |I.chart.height w-t| ≤ 1 ∧ w ∉ I.part G x v := by
    by_contra! h
    apply hf
    intro u hu w hw h₁ h₂
    have he := width hb hx (h u hu h₁) (h w hw h₂)
    exact he.le.trans (Nat.cast_le.mpr ((card_le_card (sub hv)).trans hs))
  obtain ⟨w,hw,ht,hm⟩ := hd
  rw [abs_le] at ht
  have hi : I.within w := by unfold within; omega
  have he := exits hx ha ho hw hi
  refine ⟨w,mem_filter.mpr ⟨hw,hi⟩,separate hw hm,he,?_⟩
  have hs (e) : |I.chart.height (G.src e)-I.chart.height (G.dst e)| ≤ 1 :=
    (abs_sub_comm ..).trans_le (hb.height e)
  obtain ⟨e,_,h⟩ := he
  have h₀ := abs_le.mp (hs e)
  rcases h with ⟨hh,hn⟩|⟨hh,hn⟩ <;>
    have h₁ := abs_lt.mp (diameter hx I.chart.height hs hh (self hw)) <;>
    unfold within at hn <;> omega

end Slab
end ConeMass
#print axioms ConeMass.Slab.exits
#print axioms ConeMass.Slab.diameter
#print axioms ConeMass.Slab.other
