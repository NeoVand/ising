import LocalDelete
noncomputable section
namespace FieldParity.Local
open IsingCover IsingCover.Graph Finset Real
open scoped Classical
variable {V W : Type*} (e : V ↪ W)

/-- Exchange the small replica with its copy inside a large replica. -/
def splice (s : Spin V) (t : Spin W) (w : W) :=
  if h : ∃ v, e v = w then s h.choose else t w

@[simp] theorem splice_in (s : Spin V) (t : Spin W) (v : V) :
    splice e s t (e v) = s v := by
  have h : ∃ u, e u = e v := ⟨v,rfl⟩
  rw [splice,dite_eq_left h,e.injective h.choose_spec]

def swap : Spin V × Spin W ≃ Spin V × Spin W :=
  Equiv.mk (fun z => (z.2 ∘ e,splice e z.1 z.2)) (fun z => (z.2 ∘ e,splice e z.1 z.2))
    (by
      rintro ⟨s,t⟩
      ext u
      · simp
      · by_cases h : ∃ v, e v = u
        · obtain ⟨v,rfl⟩ := h
          simp
        · simp [splice,h])
    (by
      rintro ⟨s,t⟩
      ext u
      · simp
      · by_cases h : ∃ v, e v = u
        · obtain ⟨v,rfl⟩ := h
          simp
        · simp [splice,h])

variable [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]

omit [DecidableEq V] in
theorem swap_field (s : Spin V) (t : Spin W) (h : ℝ) :
    (∏ v, field h (t (e v))) * (∏ w, field h (splice e s t w)) =
    (∏ v, field h (s v)) * ∏ w, field h (t w) := by
  let D := univ.map e
  have hr (w : W) (hw : w ∈ Dᶜ) : splice e s t w = t w := by
    have hn : ¬ ∃ v, e v = w := by simpa [D] using hw
    simp [splice,hn]
  have he : (∏ w ∈ Dᶜ, field h (splice e s t w)) = ∏ w ∈ Dᶜ, field h (t w) :=
    prod_congr rfl (fun w hw => by rw [hr w hw])
  rw [← prod_mul_prod_compl D (fun w => field h (splice e s t w)),
    ← prod_mul_prod_compl D (fun w => field h (t w)),he]
  simp only [D,prod_map,splice_in]
  ring

variable (h : ℝ) (k : V → V → ℝ) (l : W → W → ℝ)

def net : Graph V (V × V) := ⟨Prod.fst,Prod.snd,fun p => k p.1 p.2,fun _ => h⟩

def links : Finset (W × W) := univ.map (e.prodMap e)

omit [DecidableEq V] in
theorem small_factor (hc : ∀ u v, l (e u) (e v) = k u v) (t : Spin W) :
    (onSet (net h l) (links e)).weight t =
    (∏ w, field h (t w)) * ∏ p : V × V, interaction (k p.1 p.2) (t (e p.1)) (t (e p.2)) := by
  rw [weight]
  congr 1
  rw [← prod_subset (subset_univ (links e))]
  · unfold links
    rw [prod_map]
    apply prod_congr rfl
    intro p hp
    have he : (e.prodMap e) p ∈ links e := mem_map.mpr ⟨p,hp,rfl⟩
    change interaction (if (e.prodMap e) p ∈ links e then l (e p.1) (e p.2) else 0) _ _ = _
    rw [ite_eq_left he,hc]
    rfl
  · exact fun i _ hi => by simp [onSet,hi,interaction]

omit [DecidableEq V] in
theorem swap_weight (hc : ∀ u v, l (e u) (e v) = k u v) (s : Spin V) (t : Spin W) :
    (net h k).weight (t ∘ e) * (onSet (net h l) (links e)).weight (splice e s t) =
      (net h k).weight s * (onSet (net h l) (links e)).weight t := by
  rw [small_factor e h k l hc,small_factor e h k l hc]
  simp only [weight,net,Function.comp_apply,splice_in]
  rw [mul_mul_mul_comm,mul_mul_mul_comm (∏ v, field h (s v)), swap_field]
  ring

theorem restrict_avg (hc : ∀ u v, l (e u) (e v) = k u v) (A : Finset V) :
    avg (net h k) A = avg (onSet (net h l) (links e)) (A.map e) := by
  let G := net h k
  let H := onSet (net h l) (links e)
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
      rw [mul_right_comm,swap_weight e h k l hc,mul_assoc]
    _ = _ := by
      rw [Fintype.sum_prod_type]
      simp only [spinSum,Z,G,H,sum_mul,mul_sum]
      exact sum_comm

theorem net_mono (hp : 0 ≤ h) (hl : ∀ u v, 0 ≤ l u v)
    (hc : ∀ u v, l (e u) (e v) = k u v) (A : Finset V) :
    avg (net h k) A ≤ avg (net h l) (A.map e) := by
  rw [restrict_avg e h k l hc]
  exact monotone _ (fun i => hl i.1 i.2) (fun _ => hp) _ _

end FieldParity.Local
#print axioms FieldParity.Local.swap_field
#print axioms FieldParity.Local.small_factor
#print axioms FieldParity.Local.swap_weight
#print axioms FieldParity.Local.restrict_avg
#print axioms FieldParity.Local.net_mono
