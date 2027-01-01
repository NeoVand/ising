import LocalZero
import ConeTilt
noncomputable section
namespace FieldParity.Local
open IsingCover Finset Real Filter Topology IsingWind.Flat TilePressure
open WindingBand SpinOverlap
open scoped Classical
variable {κ h : ℝ} {x : Cubic}

theorem Pattern.read_card (P : Pattern) {Λ : Finset Cubic} (hL : P.sites ⊆ Λ) :
    (P.readAt Λ).1.card = P.sites.card := by
  apply card_bij (fun x _ => x.val)
  · intro v hv
    exact (mem_subtype.mp hv)
  · exact fun _ _ _ _ => Subtype.ext
  · exact fun v hv => ⟨⟨v,hL hv⟩,by simp [readAt,hv],rfl⟩

def tiltedWeight (κ h : ℝ) (z : Source x) :=
  (1 + cosh (2*h)^z.val.sites.card) * z.val.weight κ h

theorem finite_moment {V E I : Type} [Fintype V] [Fintype E] [DecidableEq V]
    (G : Graph V E) (hk : ∀ e, 0 ≤ G.K e) (hp : 0 ≤ h) (hh : ∀ v, h ≤ G.h v)
    (a b : V) (S : Finset I) (g : I → ConeMass.Mark V E)
    (hi : Set.InjOn g ↑S) (hv : ∀ i ∈ S, ConeMass.Valid G {a,b} (g i)) :
    (∑ i ∈ S, (1 + cosh (2*h)^(g i).1.card) * ConeMass.weight G (g i)) ≤
      2 * avg G {a,b} := by
  have hs : S.image g ⊆ univ.filter (ConeMass.Valid G {a,b}) := by
    intro z hz
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
    exact mem_filter.mpr ⟨mem_univ _,hv i hi⟩
  apply le_trans _ (ConeMass.tilt_bound G hk hp hh (show a ∈ ({a,b} : Finset V) by simp))
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hs (fun z _ _ =>
    mul_nonneg (by positivity) (ConeMass.weight_nonneg G hk z)))
  rw [sum_image hi]

theorem partial_moment (hk : 0 ≤ κ) (hh : 0 ≤ h) (hx : x ≠ 0)
    (S : Finset (Source x)) :
    ∑ z ∈ S, tiltedWeight κ h z ≤ 2 * two κ h x := by
  have ht := tendsto_finsetSum (s:=S) (fun z _ =>
    (z.val.read_limit hk hh).const_mul (1 + cosh (2*h)^z.val.sites.card))
  apply le_of_tendsto ht
  filter_upwards [eventually_ge_atTop ({x,0} : Finset Cubic),
    eventually_ge_atTop (S.biUnion fun z => z.val.sites)] with Λ hL hF
  have ha : x ∈ Λ := hL (by simp)
  have hb : (0:Cubic) ∈ Λ := hL (by simp)
  let G := boxNet h (cubicK κ) Λ
  let a : Λ := ⟨x,ha⟩
  let b : Λ := ⟨0,hb⟩
  let g := fun z : Source x => z.val.readAt Λ
  have hl (i : Source x) (hi : i ∈ S) : i.val.sites ⊆ Λ :=
    fun _ he => hF (mem_biUnion.mpr ⟨i,hi,he⟩)
  have hi : Set.InjOn g ↑S := fun i hi j hj he =>
    Subtype.ext (i.val.faithful (hl i hi) (hl j hj) he)
  have hv : ∀ i ∈ S, ConeMass.Valid G {a,b} (g i) :=
    fun i hi => i.val.read_valid i.property (hl i hi) ha hb hx
  have hu := finite_moment G (fun _ => cubic_pos hk _ _) hh (fun _ => le_rfl) a b S g hi hv
  have hm : a ≠ b := fun he => hx (congrArg Subtype.val he)
  have hp : avg G (pair a b) ≤ two κ h x := finite_below_bulk hb a
  rw [pair,ite_eq_right hm] at hp
  refine le_trans (le_of_eq ?_) (hu.trans (mul_le_mul_of_nonneg_left hp (by norm_num)))
  apply sum_congr rfl
  intro i hi
  exact congrArg (fun n : ℕ => (1 + cosh (2*h)^n) * ConeMass.weight G (g i))
    (i.val.read_card (hl i hi)).symm

/-- At the endpoint exponent the weighted sum is still finite. The right
side uses the full two-point function. -/
theorem source_moment (hk : 0 ≤ κ) (hh : 0 ≤ h) (hx : x ≠ 0) :
    Summable (tiltedWeight (x:=x) κ h) ∧
      (∑' z : Source x, tiltedWeight κ h z) ≤ 2 * two κ h x := by
  have hi := summable_of_sum_le (f:=tiltedWeight (x:=x) κ h)
    (fun z => mul_nonneg (by positivity) (z.val.pos_weight hk hh)) (partial_moment hk hh hx)
  exact ⟨hi,hi.tsum_le_of_sum_le (partial_moment hk hh hx)⟩

theorem exponential_size (hk : 0 ≤ κ) (hh : 0 < h) (hx : x ≠ 0) :
    Summable (fun z : Source x => cosh (2*h)^z.val.sites.card * z.val.weight κ h) ∧
      (∑' z : Source x, cosh (2*h)^z.val.sites.card * z.val.weight κ h) ≤
        2 * two κ h x - C h (cubicK κ) x 0 := by
  obtain ⟨ht,hb⟩ := source_moment hk hh.le hx
  have he := ht.hasSum.sub (bulk_components hk hh hx)
  have ha : (fun z : Source x => tiltedWeight κ h z - z.val.weight κ h) =
      fun z => cosh (2*h)^z.val.sites.card * z.val.weight κ h := by
    funext z
    simp [tiltedWeight,add_mul]
  rw [ha] at he
  exact ⟨he.summable,he.tsum_eq.trans_le (sub_le_sub hb le_rfl)⟩

end FieldParity.Local
#print axioms FieldParity.Local.Pattern.read_card
#print axioms FieldParity.Local.finite_moment
#print axioms FieldParity.Local.partial_moment
#print axioms FieldParity.Local.source_moment
#print axioms FieldParity.Local.exponential_size
