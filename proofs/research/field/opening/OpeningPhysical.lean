import OpeningEvent
import GlueComponent

/-! Disintegrate a physical torus configuration at a *specified internal
state*. Here the exterior ranges over every sourceless configuration. -/
noncomputable section
namespace Opening
open FieldGlue Finset IsingCover FieldParity
open scoped Classical
variable {V E W A : Type} {G : Graph V E} {N : Net W A}
variable [Fintype V] [Fintype E] [Fintype W] [Fintype A] [DecidableEq V]
variable (S : Split G N) (a : Charge A) (w : W)

def fixed (z : Config V E) : Prop := ∃ b, z = S.mix a b

def extend (e : E) := S.mix a (fun _ => none) (.inr e)

include w in
theorem fixed_mass [DecidableEq E] (hc : connects N a) (hs : sourceless N a) :
    event (prob G) (fixed S a) =
      internal (Fintype.card W) (edgeWt N a) * S.tau^2 := by
  have hr : event (prob G) (fixed S a) =
      ∑ b : Config S.U S.B, if FieldParity.Empty S.H b then mass G (S.mix a b)/G.Z^2 else 0 := by
    have h z : prob G z * (if fixed S a z then 1 else 0) =
        if FieldParity.Empty G z ∧ fixed S a z then mass G z/G.Z^2 else 0 := by
      unfold prob
      split_ifs <;> simp_all
    unfold event
    simp_rw [h]
    rw [← sum_filter,← sum_filter]
    symm
    refine sum_bij (fun b _ => S.mix a b) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro b hb
      exact mem_filter.mpr ⟨mem_univ _,(S.empty_iff a b).mpr ⟨hs,(mem_filter.mp hb).2⟩,b,rfl⟩
    · exact fun _ _ _ _ h => (S.inject h).2
    · intro z hz
      obtain ⟨he,b,rfl⟩ := (mem_filter.mp hz).2
      exact ⟨b,mem_filter.mpr ⟨mem_univ _,((S.empty_iff a b).mp he).2⟩,rfl⟩
  have ht : S.tau^2 = ((2:ℝ)^Fintype.card W)^2/G.Z^2 * (S.H.Z^2) := by
    unfold Split.tau
    rw [div_pow,mul_pow]; ring
  rw [hr,ht,partition S.H,← mul_assoc,mul_sum]
  apply sum_congr rfl
  intro b _
  rw [S.mass_eq w a b hc]
  split <;> ring

omit [Fintype V] [DecidableEq V] [Fintype W] in
theorem extended_cost {κ : ℝ} (hk : ∀ e, G.K e = κ) :
    bonds κ (extend S a) = edgeWt N a := by
  unfold bonds
  rw [← Fintype.prod_equiv S.edges (fun e => c κ (extend S a (S.edges e)))
    (fun e => c κ (extend S a e)) (fun _ => rfl)]
  rw [Fintype.prod_sum_type,Fintype.prod_sum_type]
  have he : ∀ e, N.K e = κ := fun i => (S.KA i).symm.trans (hk _)
  simp [extend,Split.mix,he,edgeWt,c]

omit [Fintype E] [Fintype A] in
theorem extended_size (hc : connects N a) :
    (body G (extend S a) (S.inside w)).card = Fintype.card W := by
  have he : asConfig (V := V) (extend S a) = S.mix a (fun _ => none) := by
    funext i
    rcases i with v|e
    · obtain ⟨k,rfl⟩ := S.vertices.surjective v
      cases k <;> simp [asConfig,Split.mix]
    rfl
  rw [body,he,← card_univ]
  have hm := S.marked a (fun _ => none) w hc
  symm
  refine card_bij (fun i _ => S.inside i) ?_ ?_ ?_
  · intro i _
    rw [mem_region]
    simpa [mark] using (congrFun hm (S.inside i)).trans (S.in_true i)
  · intro i _ j _ h
    exact Sum.inl.inj (S.vertices.injective h)
  · intro v hv
    obtain ⟨k,rfl⟩ := S.vertices.surjective v
    cases k with
    | inl i => exact ⟨i,mem_univ _,rfl⟩
    | inr i =>
      have hn := (congrFun hm (S.outside i)).trans (S.out_false i)
      have ht := (mem_region _).mp hv
      simp [mark,Split.outside,ht] at hn

theorem fixed_weight [DecidableEq E] {κ : ℝ} {τ : Finset V → ℝ}
    (hc : connects N a) (hs : sourceless N a) (hk : ∀ e, G.K e = κ)
    (ht : τ (body G (extend S a) (S.inside w)) = S.tau) :
    event (prob G) (fixed S a) = weight G κ τ (S.inside w) (extend S a) := by
  rw [fixed_mass S a w hc hs,weight,ht,extended_size S a w hc,extended_cost S a hk]

end Opening
#print axioms Opening.fixed_weight
#print axioms Opening.fixed_mass
#print axioms Opening.extended_cost
#print axioms Opening.extended_size
