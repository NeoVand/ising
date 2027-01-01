import LocalLimit
noncomputable section
namespace FieldParity.Local
open IsingCover IsingCover.Graph Finset Real
open scoped Classical
variable {V W : Type*} (e : V ↪ W)
  [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]

def outside : Finset (W × W) :=
  univ.filter fun p => p.1 ∉ Set.range e ∧ p.2 ∉ Set.range e

def cut := links e ∪ outside e

omit [DecidableEq V] in
theorem cut_disjoint : Disjoint (links e) (outside e) := by
  rw [Finset.disjoint_left]
  intro p hp hu
  obtain ⟨⟨u,v⟩,_,rfl⟩ := mem_map.mp hp
  exact (mem_filter.mp hu).2.1 ⟨u,rfl⟩

variable (h : ℝ) (k : V → V → ℝ) (l : W → W → ℝ)

def outer (t : Spin W) :=
  ∏ p ∈ outside e, interaction (l p.1 p.2) (t p.1) (t p.2)

omit [DecidableEq V] in
theorem cut_factor (t : Spin W) :
    (onSet (net h l) (cut e)).weight t =
      (onSet (net h l) (links e)).weight t * outer e l t := by
  have he (S : Finset (W × W)) :
      (onSet (net h l) S).weight t = (∏ w, field h (t w)) *
        ∏ p ∈ S, interaction (l p.1 p.2) (t p.1) (t p.2) := by
    rw [weight]
    congr 1
    rw [← prod_subset (subset_univ S)]
    · exact prod_congr rfl fun i hi => by simp [onSet,net,hi]
    · exact fun i _ hi => by simp [onSet,hi,interaction]
  rw [he,he,cut,prod_union (cut_disjoint e),mul_assoc]
  rfl

omit [DecidableEq V] in
theorem swap_cut (hc : ∀ u v, l (e u) (e v) = k u v) (s : Spin V) (t : Spin W) :
    (net h k).weight (t ∘ e) * (onSet (net h l) (cut e)).weight (splice e s t) =
      (net h k).weight s * (onSet (net h l) (cut e)).weight t := by
  have hh : outer e l (splice e s t) = outer e l t := by
    apply prod_congr rfl
    intro i hi
    obtain ⟨ha,hb⟩ := (mem_filter.mp hi).2
    change ¬∃ v, e v = i.1 at ha
    change ¬∃ v, e v = i.2 at hb
    rw [splice,dite_eq_right ha,splice,dite_eq_right hb]
  rw [cut_factor,cut_factor,hh,← mul_assoc,← mul_assoc,swap_weight e h k l hc]

theorem cut_avg (hc : ∀ u v, l (e u) (e v) = k u v) (A : Finset V) :
    avg (net h k) A = avg (onSet (net h l) (cut e)) (A.map e) := by
  let G := net h k
  let H := onSet (net h l) (cut e)
  have hi (t : Spin W) : monomial (A.map e) t = monomial A (t ∘ e) := prod_map A e (fun v => spin (t v))
  unfold avg
  rw [div_eq_div_iff G.Z_pos.ne' H.Z_pos.ne',mul_comm (spinSum H _)]
  let F := fun z : Spin V × Spin W => G.weight z.1 * monomial A z.1 * H.weight z.2
  calc
    _ = ∑ z, F z := by
      rw [Fintype.sum_prod_type]
      simp only [F,spinSum,Z,G,H,sum_mul,mul_sum]
      exact sum_comm
    _ = ∑ z, F (swap e z) := (Equiv.sum_comp (swap e) F).symm
    _ = ∑ z : Spin V × Spin W, G.weight z.1 * (H.weight z.2 * monomial (A.map e) z.2) := by
      apply sum_congr rfl
      rintro ⟨s,t⟩ _
      simp only [F,swap,Equiv.coe_fn_mk,hi,G,H]
      rw [mul_right_comm,swap_cut e h k l hc,mul_assoc]
    _ = _ := by
      rw [Fintype.sum_prod_type]
      simp only [spinSum,Z,G,H,sum_mul,mul_sum]
      exact sum_comm


def boundaryEdges :=
  univ.filter fun p : W × W => p ∉ cut e ∧ l p.1 p.2 ≠ 0

omit [DecidableEq V] in
theorem restore :
    onSet (net h l) (cut e ∪ boundaryEdges e l) = net h l := by
  have hu : (fun i : W × W => if i ∈ cut e ∪ boundaryEdges e l then l i.1 i.2 else 0)
      = (fun i : W × W => l i.1 i.2) := by
    funext i
    by_cases he : i ∈ cut e
    · simp [he]
    · by_cases hn : l i.1 i.2 = 0 <;> simp [boundaryEdges,he,hn]
  exact congrArg (fun f => Graph.mk Prod.fst Prod.snd f (fun _ => h)) hu

theorem screen (hp : 0 ≤ h) (hl : ∀ u v, 0 ≤ l u v)
    (hc : ∀ u v, l (e u) (e v) = k u v) (A : Finset V) {d : ℕ}
    (hd : ∀ i ∈ boundaryEdges e l, Apart (net h l) (A.map e) (foot (net h l) i) d) :
    0 ≤ avg (net h l) (A.map e) - avg (net h k) A ∧
    avg (net h l) (A.map e) - avg (net h k) A ≤ (boundaryEdges e l).card * cost h d := by
  have ht := response (net h l) (fun i => hl _ _) hp (fun _ => le_rfl) (cut e)
    (boundaryEdges e l) (A.map e) (fun _ => d) hd
  rw [cut_avg e h k l hc]
  rwa [restore,sum_const,nsmul_eq_mul] at ht

end FieldParity.Local
#print axioms FieldParity.Local.cut_factor
#print axioms FieldParity.Local.swap_cut
#print axioms FieldParity.Local.cut_avg
#print axioms FieldParity.Local.restore
#print axioms FieldParity.Local.screen
