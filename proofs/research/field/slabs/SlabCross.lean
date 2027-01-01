import SlabAxis
import SlabPiece

/-! Slab estimates for the physical cubic lattice. -/
noncomputable section
namespace FieldParity.Local.Slabs
open IsingCover Finset Real Filter Topology IsingWind.Flat TilePressure
open scoped Classical
variable {κ h : ℝ}

theorem sub_card {A Λ : Finset Cubic} (ha : A ⊆ Λ) :
    (A.subtype (· ∈ Λ)).card = A.card := by
  apply card_bij (fun x _ => x.val)
  · intro v hv
    exact mem_subtype.mp hv
  · exact fun _ _ _ _ => Subtype.ext
  exact fun v hv => ⟨⟨v,ha hv⟩,mem_subtype.mpr hv,rfl⟩

theorem sub_sum {A Λ : Finset Cubic} (ha : A ⊆ Λ) (f : Cubic → ℝ) :
    (∑ x ∈ A.subtype (· ∈ Λ), f x.val) = ∑ x ∈ A, f x := by
  apply sum_bij (fun x _ => x.val)
  · intro v hv
    exact mem_subtype.mp hv
  · exact fun _ _ _ _ => Subtype.ext
  · exact fun v hv => ⟨⟨v,ha hv⟩,mem_subtype.mpr hv,rfl⟩
  exact fun _ _ => rfl

theorem sub_total {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
    {G : Graph V E} (hk : ∀ e, 0 ≤ G.K e) {M : Finset V}
    {F : Finset (ConeMass.Mark V E)} (hv : ∀ x ∈ F, ConeMass.Valid G M x) :
    (∑ x ∈ F, ConeMass.weight G x) ≤ ConeMass.Chart.total G M := by
  unfold ConeMass.Chart.total
  apply sum_le_sum_of_subset_of_nonneg
  · exact fun x hx => mem_filter.mpr ⟨mem_univ _,hv x hx⟩
  exact fun x _ _ => ConeMass.weight_nonneg _ hk _

theorem finite_many {I V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
    (G : Graph V E) (hk : ∀ e, 0 ≤ G.K e) (hh : ∀ v, 0 ≤ G.h v)
    {A B : Finset V} (hab : Disjoint A B) (hb : Odd B.card)
    (F : Finset I) (g : I → ConeMass.Mark V E) (hi : Set.InjOn g (F:Set I))
    (hv : ∀ x ∈ F, ConeMass.Valid G (A ∪ B) (g x)) :
    (∑ x ∈ F, ConeMass.weight G (g x)) ≤ ∑ u ∈ A, ∑ v ∈ B, G.covariance u v := by
  have h := ConeMass.multi G hk hh hab hb
  have he : (fun a b : V => Classical.propDecidable (a=b)) = (inferInstance : DecidableEq V) := Subsingleton.elim _ _
  rw [he] at h
  apply le_trans _ h
  rw [←sum_image hi]
  apply sub_total hk
  intro x hx
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
  exact hv _ hp

theorem many_marks (hk : 0 ≤ κ) (hh : 0 ≤ h)
    {A B : Finset Cubic} (hab : Disjoint A B) (hb : Odd B.card)
    (F : Finset Pattern) (hf : ∀ P ∈ F, Piece (A ∪ B) P) :
    ∑ P ∈ F, P.weight κ h ≤ ∑ u ∈ A, ∑ v ∈ B, C h (cubicK κ) u v := by
  have h₀ := tendsto_finsetSum (s:=F) fun P _ => P.read_limit hk hh
  have h₁ := tendsto_finsetSum (s:=A) fun u _ =>
    tendsto_finsetSum (s:=B) fun v _ => limit_C h _ hh (cubic_pos hk) u v
  apply le_of_tendsto_of_tendsto h₀ h₁
  filter_upwards [eventually_ge_atTop A,eventually_ge_atTop B,
    eventually_ge_atTop (F.biUnion Pattern.sites)] with Λ ha hb' hL
  let G := boxNet h (cubicK κ) Λ
  let S := A.subtype (· ∈ Λ)
  let T := B.subtype (· ∈ Λ)
  have hl (P) (hP : P ∈ F) : P.sites ⊆ Λ :=
    fun _ he => hL (mem_biUnion.mpr ⟨P,hP,he⟩)
  let g := fun P : Pattern => P.readAt Λ
  have hi : Set.InjOn g (F:Set Pattern) := fun P hP Q hQ he =>
    P.faithful (hl _ hP) (hl _ hQ) he
  have hK (e) : 0 ≤ G.K e := cubic_pos hk _ _
  have hs : Disjoint S T := disjoint_left.mpr (fun _ hu hv =>
    disjoint_left.mp hab (mem_subtype.mp hu) (mem_subtype.mp hv))
  have ht : Odd T.card := (sub_card hb').symm ▸ hb
  have hg (P) (hP : P ∈ F) : ConeMass.Valid G (S ∪ T) (g P) := by
    have he : S ∪ T = (A ∪ B).subtype (· ∈ Λ) := by ext; simp [S,T]
    rw [he]
    exact read (hf _ hP) (hl _ hP)
  refine (finite_many G hK (fun _ => hh) hs ht F g hi hg).trans_eq ?_
  rw [←sub_sum ha]
  apply sum_congr rfl
  intro u _
  rw [←sub_sum hb']
  apply sum_congr rfl
  intro v _
  exact (same_box h (cubicK κ) u.property v.property).symm

theorem crossing (hk : 0 < κ) (hh : 0 ≤ h)
    {A B : Finset Cubic} (hab : Disjoint A B) (hb : Odd B.card) (d : ℕ)
    (ha : ∀ u ∈ A, ∀ v ∈ B, u 0 = v 0 + d)
    (F : Finset Pattern) (hf : ∀ P ∈ F, Piece (A ∪ B) P) :
    ∑ P ∈ F, P.weight κ h ≤ A.card * (B.card:ℝ) * exp (-axial hk hh * d) := by
  have hs := sum_le_sum (s:=A) (fun u hu => sum_le_sum (s:=B)
    (fun v hv => axial_bound hk hh u v d (ha _ hu _ hv)))
  apply (many_marks hk.le hh hab hb F hf).trans
  simpa only [sum_const,nsmul_eq_mul,mul_assoc] using hs

end FieldParity.Local.Slabs
#print axioms FieldParity.Local.Slabs.many_marks
#print axioms FieldParity.Local.Slabs.crossing
