import ColorSum
noncomputable section
open IsingCover IsingCover.Graph FieldParity Real Finset
open scoped Classical
namespace FieldColor
variable {V E : Type*} (G : Graph V E) (a : Config V E)
variable [Fintype V] [Fintype E] [DecidableEq V]

def cluster (r : V) := univ.filter (fun v => FieldParity.rep G a v = r)

def oneColor (f : Mask E) (z : ℝ) (r : V) (b : Bool) : ℝ :=
  if b then flux G a f (mark G a r) * z ^ (cluster G a r).card else 1

theorem factor_at (f : Mask E) (z : ℝ) (t : Spin V) (ht : Valid G a t) (r : V) :
    flux G a f (fun v => t v && mark G a r v) *
      (∏ v ∈ cluster G a r, fug z (t v)) = oneColor G a f z r (t r) := by
  have hx (v) (hv : FieldParity.rep G a v = r) : t v = t r := by
    rw [← hv,constant_label G a ht]
  have hc : (∏ v ∈ cluster G a r, fug z (t v)) = (fug z (t r))^(cluster G a r).card := by
    rw [← Finset.prod_const]
    exact prod_congr rfl fun i hi => by rw [hx i (mem_filter.mp hi).2]
  have he : (fun v => t v && mark G a r v) = if t r then mark G a r else fun _ => false := by
    funext v
    by_cases hr : FieldParity.rep G a v = r
    · simp only [hx v hr,mark,hr,decide_true]
      cases t r <;> simp [mark,hr]
    · cases t r <;> simp [mark,hr]
  have h0 : flux G a f (fun _ => false) = 1 := by simp [flux,left,phase,ε]
  rw [hc,he]
  cases h : t r <;> simp [oneColor,fug,h0]

theorem root_product (f : Mask E) (z : ℝ) (t : {t // Valid G a t}) :
    flux G a f t * dye z t.val =
    ∏ r : {r // Roots G a r}, oneColor G a f z r.val (readLabel G a t r) := by
  rw [decompose,dye,← prod_fiberwise univ (FieldParity.rep G a) (fun v => fug z (t.val v)),← prod_mul_distrib]
  have H := factor_at G a f z t.val t.property
  unfold cluster at H
  simp_rw [H]
  rw [← Fintype.prod_subtype_mul_prod_subtype (Roots G a)]
  have hm (r : {r // ¬ Roots G a r}) :
      oneColor G a f z r.val (t.val r.val) = 1 := by
    by_cases hr : t.val r.val = true
    · have hn : FieldParity.rep G a r.val ≠ r.val :=
        fun he => r.property ⟨he,free_label G a t.property hr⟩
      have hz : cluster G a r.val = ∅ := by
        ext v
        simp only [cluster,mem_filter,mem_univ,true_and,notMem_empty,iff_false]
        intro h
        exact hn (h ▸ rep_rep G a v)
      have hw : mark G a r.val = fun _ => false := by
        funext v
        apply decide_eq_false
        intro h
        exact hn (h ▸ rep_rep G a v)
      simp [oneColor,hr,hz,hw,flux,left,phase,ε]
    · simp [oneColor,hr]
  rw [prod_eq_one (s:=univ) (fun r _ => hm r),mul_one]
  rfl

theorem product_formula (f : Mask E) (z : ℝ) :
    colors G a f z =
    ∏ r : {r // Roots G a r}, (1 + flux G a f (mark G a r.val) * z ^ (cluster G a r.val).card) := by
  unfold colors
  rw [← Fintype.sum_subtype_add_sum_subtype (Valid G a)]
  have h : (∑ t : {t // ¬ Valid G a t}, gate G a t * flux G a f t * dye z t.val) = 0 :=
    sum_eq_zero fun i _ => by simp [gate_zero G a i.property]
  rw [h,add_zero]
  let W := fun (r : {r // Roots G a r}) b => oneColor G a f z r.val b
  calc
    _ = ∑ t : {t // Valid G a t}, ∏ r, W r (labelEquiv G a t r) := by
      refine sum_congr rfl fun t _ => ?_
      rw [valid_gate G a t.property,one_mul,root_product G a f z t]
      rfl
    _ = ∑ y : {r // Roots G a r} → Bool, ∏ r, W r (y r) :=
      Equiv.sum_comp (labelEquiv G a) (fun y => ∏ r, W r (y r))
    _ = _ := by
      rw [← Fintype.prod_sum (κ:=fun _ => Bool) W]
      apply prod_congr rfl
      intro i _
      simp [W,oneColor,add_comm]

end FieldColor
#print axioms FieldColor.factor_at
#print axioms FieldColor.root_product
#print axioms FieldColor.product_formula
