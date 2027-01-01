import LocalStep
noncomputable section
namespace FieldParity.Local
open IsingCover IsingCover.Graph Finset Real
open scoped Classical
variable {V E : Type*} (G : Graph V E) (a : Config V E)
variable [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

def cost (h : ℝ) (d : ℕ) := 4 / (1 + cosh (2*h)^(d+1))

theorem cost_pos (h : ℝ) (d : ℕ) : 0 < cost h d := by
  have := cosh_pos (2*h)
  unfold cost
  positivity

omit [Fintype V] [Fintype E] [DecidableEq V] in
theorem apart_sub {A B : Finset V} {d : ℕ} (hd : Apart G A B d) (S : Finset E) :
    Apart (onSet G S) A B d := by
  intro x hx y hy
  obtain ⟨p,hs,he⟩ := hd x hx y hy
  refine ⟨p,fun e hne => hs e ?_,he⟩
  intro h
  exact hne (by simp [onSet,h])

omit [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] in
theorem apart_zero (A B : Finset V) : Apart G A B 0 :=
  fun _ _ _ _ => ⟨fun _ => 0,fun _ _ => by norm_num,by simp⟩

theorem response (hK : ∀ i, 0 ≤ G.K i) {h : ℝ} (hp : 0 ≤ h) (hh : ∀ v, h ≤ G.h v)
    (S T : Finset E) (A : Finset V) (d : E → ℕ)
    (hd : ∀ e ∈ T, Apart G A (foot G e) (d e)) :
    0 ≤ avg (onSet G (S ∪ T)) A - avg (onSet G S) A ∧
    avg (onSet G (S ∪ T)) A - avg (onSet G S) A ≤ ∑ e ∈ T, cost h (d e) := by
  induction T using Finset.induction_on with
  | empty => simp
  | @insert e T he ih =>
    obtain ⟨hi,hj⟩ := ih (fun i hi => hd i (mem_insert_of_mem hi))
    rw [union_insert,Finset.sum_insert he]
    by_cases hc : e ∈ S ∪ T
    · rw [insert_eq_of_mem hc]
      exact ⟨hi,hj.trans (le_add_of_nonneg_left (cost_pos _ _).le)⟩
    obtain ⟨ha,hb⟩ := increment G hK (fun i => hp.trans (hh i)) hc A
    have ht := mixing _ (onK G hK (S ∪ T)) hp hh
      (apart_sub G (hd e (mem_insert_self _ _)) (S ∪ T))
    have hm : (foot G e).card ≤ 2 := by
      unfold foot
      split_ifs with hx <;> simp [hx]
    have hu : cov (onSet G (S ∪ T)) A (foot G e) ≤ cost h (d e) := by
      apply ht.trans
      have hv : ((foot G e).card:ℝ) ≤ 2 := by exact_mod_cast hm
      have := cosh_pos (2*h)
      exact div_le_div_of_nonneg_right (by linarith) (by positivity)
    exact ⟨by linarith only [hi,ha],by linarith only [hj,hb,hu]⟩

theorem monotone (hK : ∀ i, 0 ≤ G.K i) (hh : ∀ v, 0 ≤ G.h v)
    (S : Finset E) (A : Finset V) : avg (onSet G S) A ≤ avg G A := by
  have ht := (response G hK le_rfl hh S univ A (fun _ => 0)
    (fun _ _ => apart_zero G _ _)).1
  rwa [union_eq_right.mpr (subset_univ S),all_on,sub_nonneg] at ht

theorem log_insert (hK : ∀ i, 0 ≤ G.K i) (hh : ∀ v, 0 ≤ G.h v)
    {S : Finset E} {e : E} (he : e ∉ S) :
    log (onSet G (insert e S)).Z = log (onSet G S).Z + log (gain G S e) := by
  rw [Z_insert G he,log_mul (onSet G S).Z_pos.ne'
    (zero_lt_one.trans_le (gained G hK hh S e).1).ne']

theorem log_gain (hK : ∀ i, 0 ≤ G.K i) {h : ℝ} (hp : 0 ≤ h) (hh : ∀ v, h ≤ G.h v)
    (S T : Finset E) (e : E) (d : E → ℕ)
    (hd : ∀ i ∈ T, Apart G (foot G e) (foot G i) (d i)) :
    0 ≤ log (gain G (S ∪ T) e) - log (gain G S e) ∧
    log (gain G (S ∪ T) e) - log (gain G S e) ≤ ∑ i ∈ T, cost h (d i) := by
  obtain ⟨ha,hb⟩ := response G hK hp hh S T _ d hd
  obtain ⟨hc,he⟩ := gained G hK (fun i => hp.trans (hh i)) S e
  have hu := zero_lt_one.trans_le hc
  have hx := sinh_nonneg_iff.mpr (hK e)
  have hdif : gain G (S ∪ T) e - gain G S e =
      sinh (G.K e) * (avg (onSet G (S ∪ T)) (foot G e) - avg (onSet G S) (foot G e)) := by
    unfold gain
    ring
  have hv := sub_nonneg.mp (hdif.symm ▸ mul_nonneg hx ha :
    0 ≤ gain G (S ∪ T) e - gain G S e)
  refine ⟨sub_nonneg.mpr (log_le_log hu hv),?_⟩
  rw [← log_div (hu.trans_le hv).ne' hu.ne']
  refine (log_le_sub_one_of_pos (div_pos (hu.trans_le hv) hu)).trans ?_
  rw [div_sub_one hu.ne',hdif,div_le_iff₀ hu,mul_comm _ (gain G S e)]
  exact mul_le_mul he hb ha hu.le

theorem log_single (hK : ∀ i, 0 ≤ G.K i) (hh : ∀ v, 0 ≤ G.h v)
    (S : Finset E) (e : E) :
    0 ≤ log (gain G S e) ∧ log (gain G S e) ≤ G.K e := by
  have ht := (gained G hK hh S e).1
  refine ⟨log_nonneg ht,?_⟩
  have hm : avg (onSet G S) (foot G e) ≤ 1 := by
    exact (div_le_one (onSet G S).Z_pos).mpr ((le_abs_self _).trans (sum_bound _ _))
  have hu := mul_le_of_le_one_right (sinh_nonneg_iff.mpr (hK e)) hm
  refine (log_le_log (zero_lt_one.trans_le ht) (y:=exp (G.K e)) ?_).trans (log_exp _).le
  apply (add_le_add_right hu (cosh (G.K e))).trans
  rw [cosh_eq,sinh_eq]
  linarith

def cross (S T U : Finset E) :=
  log (onSet G (S ∪ T ∪ U)).Z + log (onSet G S).Z -
    log (onSet G (S ∪ T)).Z - log (onSet G (S ∪ (U \ T))).Z

theorem mixed (hK : ∀ i, 0 ≤ G.K i) {h : ℝ} (hp : 0 ≤ h) (hh : ∀ v, h ≤ G.h v)
    (S T U : Finset E) (d : E → E → ℕ)
    (hd : ∀ e ∈ U, ∀ i ∈ T, Apart G (foot G e) (foot G i) (d e i)) :
    0 ≤ cross G S T U ∧ cross G S T U ≤
    ∑ e ∈ U, ∑ i ∈ T, cost h (d e i) := by
  have hh' (i : V) := hp.trans (hh i)
  induction U using Finset.induction_on with
  | empty => simp [cross]
  | @insert e U he ih =>
    obtain ⟨hl,hu⟩ := ih (fun i hi => hd i (mem_insert_of_mem hi))
    rw [Finset.sum_insert he]
    have hm : 0 ≤ ∑ i ∈ T, cost h (d e i) := sum_nonneg (fun _ _ => (cost_pos _ _).le)
    have hr : S ∪ T ∪ U = S ∪ U ∪ T := by ext; simp [or_comm]
    unfold cross at hl hu ⊢
    rw [hr] at hl hu
    rw [union_insert,hr]
    by_cases ht : e ∈ T
    · have ht' : insert e U \ T = U \ T := by ext; simp; grind
      rw [insert_eq_of_mem (mem_union_right _ ht),ht']
      exact ⟨hl,hu.trans (le_add_of_nonneg_left hm)⟩
    have ht' : insert e U \ T = insert e (U \ T) := by ext; simp; grind
    rw [ht',union_insert]
    have heq : S ∪ U ∪ T = S ∪ (U \ T) ∪ T := by ext; simp
    rw [heq] at hl hu ⊢
    by_cases hc : e ∈ S ∪ (U \ T)
    · rw [insert_eq_of_mem (mem_union_left T hc),insert_eq_of_mem hc]
      exact ⟨hl,hu.trans (le_add_of_nonneg_left hm)⟩
    have hy : e ∉ S ∪ (U \ T) ∪ T := fun h' => (mem_union.mp h').elim hc ht
    rw [log_insert G hK hh' hy,log_insert G hK hh' hc]
    obtain ⟨h₁,h₂⟩ := log_gain G hK hp hh (S ∪ (U \ T)) T e (d e) (hd _ (mem_insert_self _ _))
    constructor <;> linarith


theorem gain_set (hK : ∀ i, 0 ≤ G.K i) (hh : ∀ v, 0 ≤ G.h v) (S T : Finset E) :
    0 ≤ log (onSet G (S ∪ T)).Z - log (onSet G S).Z ∧
    log (onSet G (S ∪ T)).Z - log (onSet G S).Z ≤ ∑ i ∈ T, G.K i := by
  induction T using Finset.induction_on with
  | empty => simp
  | @insert e T he ih =>
    rw [union_insert,Finset.sum_insert he]
    by_cases hc : e ∈ S ∪ T
    · rw [insert_eq_of_mem hc]
      exact ⟨ih.1,ih.2.trans (le_add_of_nonneg_left (hK e))⟩
    rw [log_insert G hK hh hc]
    obtain ⟨hl,hu⟩ := log_single G hK hh (S ∪ T) e
    constructor <;> linarith [ih.1,ih.2]

/-- S stays, T and U are the two private sets of deleted bonds, C the common bonds. -/
theorem deletion (hK : ∀ i, 0 ≤ G.K i) {h : ℝ} (hp : 0 ≤ h) (hh : ∀ v, h ≤ G.h v)
    (S T U C : Finset E) (ht : Disjoint U T) (d : E → E → ℕ)
    (hd : ∀ e ∈ U, ∀ i ∈ T, Apart G (foot G e) (foot G i) (d e i)) :
    let I := log (onSet G (S ∪ T ∪ U ∪ C)).Z + log (onSet G S).Z -
      log (onSet G (S ∪ T)).Z - log (onSet G (S ∪ U)).Z
    0 ≤ I ∧ I ≤ (∑ e ∈ C, G.K e) + ∑ e ∈ U, ∑ i ∈ T, cost h (d e i) := by
  intro I
  obtain ⟨ha,hb⟩ := mixed G hK hp hh S T U d hd
  obtain ⟨hc,he⟩ := gain_set G hK (fun i => hp.trans (hh i)) (S ∪ T ∪ U) C
  unfold cross at ha hb
  rw [sdiff_eq_self_of_disjoint ht] at ha hb
  unfold I
  constructor <;> linarith

end FieldParity.Local
#print axioms FieldParity.Local.response
#print axioms FieldParity.Local.monotone
#print axioms FieldParity.Local.log_gain
#print axioms FieldParity.Local.log_single
#print axioms FieldParity.Local.mixed
#print axioms FieldParity.Local.gain_set
#print axioms FieldParity.Local.deletion
