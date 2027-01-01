import GlueBulkSwitchFinite
/-! Bulk switching for a fixed site. The omitted visit mass is bounded
by the omitted total mass for every finite subfamily, so passage to the
limit needs only completeness of the two-source expansion. -/
noncomputable section
namespace FieldParity.Local
open IsingCover Finset Filter Topology IsingWind.Flat
open scoped Classical
variable {κ : ℝ} {x : Cubic}

theorem bulk_visit_cut (hk : 0 ≤ κ) (hx : x ≠ 0) (y : Cubic) (S : Finset (Source x)) :
    let Y := ∑ z ∈ S, if y ∈ z.val.sites then z.val.weight κ 0 else 0
    Y ≤ contact κ 0 x y ∧
      contact κ 0 x y - Y ≤ C 0 (cubicK κ) x 0 - ∑ z ∈ S, z.val.weight κ 0 := by
  let w := fun (Λ : Finset Cubic) (i : Source x) =>
    ConeMass.weight (boxNet 0 (cubicK κ) Λ) (i.val.readAt Λ)
  let Y := fun Λ => ∑ i ∈ S, if y ∈ i.val.sites then w Λ i else 0
  let U := fun Λ => ∑ i ∈ S, w Λ i
  let p := fun Λ => momentAt 0 (cubicK κ) (pair y x) Λ *
    momentAt 0 (cubicK κ) (pair y 0) Λ
  have hy : Tendsto Y atTop (𝓝 (∑ z ∈ S, if y ∈ z.val.sites then z.val.weight κ 0 else 0)) := by
    refine tendsto_finsetSum (s:=S) (fun i _ => ?_)
    by_cases hi : y ∈ i.val.sites
    · simp only [hi,ite_true]
      exact i.val.read_limit hk le_rfl
    · simp only [hi,ite_false]
      exact tendsto_const_nhds
  have hu : Tendsto U atTop (𝓝 (∑ i ∈ S, i.val.weight κ 0)) :=
    tendsto_finsetSum (s:=S) (fun i _ => i.val.read_limit hk le_rfl)
  have hp : Tendsto p atTop (𝓝 (contact κ 0 x y)) :=
    (limit 0 _ le_rfl (cubic_pos hk) _).mul (limit 0 _ le_rfl (cubic_pos hk) _)
  have hn : ∀ᶠ Λ in atTop, Y Λ ≤ p Λ ∧ p Λ - Y Λ ≤ CAt 0 (cubicK κ) x 0 Λ - U Λ := by
    filter_upwards [eventually_ge_atTop ({x,0,y} : Finset Cubic),
      eventually_ge_atTop (S.biUnion fun i => i.val.sites)] with Λ hL hF
    have ha : x ∈ Λ := hL (by simp)
    have hb : (0:Cubic) ∈ Λ := hL (by simp)
    have hc : y ∈ Λ := hL (by simp)
    let a : Λ := ⟨x,ha⟩
    let b : Λ := ⟨0,hb⟩
    let c : Λ := ⟨y,hc⟩
    let G := boxNet 0 (cubicK κ) Λ
    let g := fun i : Source x => i.val.readAt Λ
    have ht (i : Source x) (hi : i ∈ S) : i.val.sites ⊆ Λ :=
      fun _ he => hF (mem_biUnion.mpr ⟨i,hi,he⟩)
    have hi : Set.InjOn g ↑S := fun i hi j hj h' =>
      Subtype.ext (i.val.faithful (ht i hi) (ht j hj) h')
    have hv : ∀ i ∈ S, ConeMass.Valid G {a,b} (g i) :=
      fun i hi => i.val.read_valid i.property (ht i hi) ha hb hx
    have he : Y Λ = ∑ i ∈ S, if c ∈ (g i).1 then ConeMass.weight G (g i) else 0 := by
      simp only [Y,w,g,G,Pattern.readAt,mem_subtype,c]
    have eq : p Λ = avg G (pair c a) * avg G (pair c b) :=
      congrArg₂ (· * ·) (moment_pair c a) (moment_pair c b)
    rw [he,eq,same_box _ _ ha hb]
    exact visit_cut G (fun _ => cubic_pos hk _ _) (fun _ => rfl)
      (fun h' => hx (congrArg Subtype.val h')) c S g hi hv
  exact ⟨le_of_tendsto_of_tendsto hy hp (hn.mono fun _ h => h.1),
    le_of_tendsto_of_tendsto (hp.sub hy) ((limit_C 0 _ le_rfl (cubic_pos hk) x 0).sub hu)
      (hn.mono fun _ h => h.2)⟩

theorem bulk_switch (hk : 0 ≤ κ) (hx : x ≠ 0)
    (hs : HasSum (fun z : Source x => z.val.weight κ 0) (C 0 (cubicK κ) x 0))
    (y : Cubic) :
    HasSum (fun z : Source x => if y ∈ z.val.sites then z.val.weight κ 0 else 0)
      (contact κ 0 x y) := by
  rw [HasSum,Metric.tendsto_nhds] at hs ⊢
  intro ε he
  filter_upwards [hs ε he] with S hS
  obtain ⟨hu,hl⟩ := bulk_visit_cut hk hx y S
  rw [Real.dist_eq,abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr hu)]
  rw [Real.dist_eq,abs_sub_comm] at hS
  exact lt_of_le_of_lt (hl.trans (le_abs_self _)) hS

end FieldParity.Local
#print axioms FieldParity.Local.bulk_visit_cut
#print axioms FieldParity.Local.bulk_switch

