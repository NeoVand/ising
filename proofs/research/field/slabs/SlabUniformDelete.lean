import SlabUniformWindow
import SlabBulk

/-! A version of site deletion uniform as h tends to zero. -/
noncomputable section
namespace FieldParity.Local.Zero.Screen
open IsingCover IsingCover.Graph Finset Real Filter Topology
open Slabs (log_remove removed)
open scoped Classical

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  {G : Graph V E} {c : ℝ}

theorem log_gain (hctrl : ∀ R, Control (onSet G R) c)
    (hK : ∀ i, 0 ≤ G.K i) (hh : ∀ v, 0 ≤ G.h v)
    (S T : Finset E) (e : E) (d : E → ℕ)
    (hd : ∀ i ∈ T, Apart G (foot G e) (foot G i) (d i)) :
    0 ≤ log (gain G (S ∪ T) e) - log (gain G S e) ∧
    log (gain G (S ∪ T) e) - log (gain G S e) ≤ ∑ i ∈ T, edgeCost c (d i) := by
  obtain ⟨ha,hb⟩ := response hctrl hK hh S T _ d hd
  obtain ⟨hc,he⟩ := gained G hK hh S e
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

theorem mixed (hctrl : ∀ R, Control (onSet G R) c)
    (hK : ∀ i, 0 ≤ G.K i) (hh : ∀ v, 0 ≤ G.h v)
    (S T U : Finset E) (d : E → E → ℕ)
    (hd : ∀ e ∈ U, ∀ i ∈ T, Apart G (foot G e) (foot G i) (d e i)) :
    0 ≤ cross G S T U ∧ cross G S T U ≤
    ∑ e ∈ U, ∑ i ∈ T, edgeCost c (d e i) := by
  have hh' (i : V) := hh i
  induction U using Finset.induction_on with
  | empty => simp [cross]
  | @insert e U he ih =>
    obtain ⟨hl,hu⟩ := ih (fun i hi => hd i (mem_insert_of_mem hi))
    rw [Finset.sum_insert he]
    have hm : 0 ≤ ∑ i ∈ T, edgeCost c (d e i) := sum_nonneg (fun _ _ => (edgeCost_pos _ _).le)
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
    obtain ⟨h₁,h₂⟩ := log_gain hctrl hK hh (S ∪ (U \ T)) T e (d e) (hd _ (mem_insert_self _ _))
    constructor <;> linarith


theorem deletion (hctrl : ∀ R, Control (onSet G R) c)
    (hK : ∀ i, 0 ≤ G.K i) (hh : ∀ v, 0 ≤ G.h v)
    (S T U C : Finset E) (ht : Disjoint U T) (d : E → E → ℕ)
    (hd : ∀ e ∈ U, ∀ i ∈ T, Apart G (foot G e) (foot G i) (d e i)) :
    let I := log (onSet G (S ∪ T ∪ U ∪ C)).Z + log (onSet G S).Z -
      log (onSet G (S ∪ T)).Z - log (onSet G (S ∪ U)).Z
    0 ≤ I ∧ I ≤ (∑ e ∈ C, G.K e) + ∑ e ∈ U, ∑ i ∈ T, edgeCost c (d e i) := by
  intro I
  obtain ⟨ha,hb⟩ := mixed hctrl hK hh S T U d hd
  obtain ⟨hc,he⟩ := gain_set G hK hh (S ∪ T ∪ U) C
  unfold cross at ha hb
  rw [sdiff_eq_self_of_disjoint ht] at ha hb
  unfold I
  constructor <;> linarith

theorem delete_two (hctrl : ∀ R, Control (onSet G R) c)
    (hk : ∀ e, 0 ≤ G.K e) (hh : ∀ v, 0 ≤ G.h v) (A B : Finset V) (hab : Disjoint A B)
    (d : E → E → ℕ)
    (hd : ∀ e ∈ removed G B, ∀ f ∈ removed G A, Apart G (foot G e) (foot G f) (d e f)) :
    ConeMass.tau G (A ∪ B) ≤ ConeMass.tau G A * ConeMass.tau G B *
      exp ((∑ e ∈ removed G A ∩ removed G B, G.K e) +
        ∑ e ∈ removed G B, ∑ f ∈ removed G A, edgeCost c (d e f)) := by
  let X := removed G A
  let Y := removed G B
  let S := univ \ (X ∪ Y)
  have hm := (deletion hctrl hk hh S (X\Y) (Y\X) (X∩Y)
    (disjoint_left.mpr (fun _ hy hx => (mem_sdiff.mp hy).2 (mem_sdiff.mp hx).1))
    d (fun e he f hf => hd e (mem_sdiff.mp he).1 f (mem_sdiff.mp hf).1)).2
  have hb : S ∪ (X \ Y) = univ \ Y := by unfold S; ext; simp; tauto
  have ha : S ∪ (Y \ X) = univ \ X := by unfold S; ext; simp; tauto
  have he : S ∪ (X\Y) ∪ (Y\X) ∪ (X∩Y) = univ := by unfold S; ext; simp; tauto
  have hu : X ∪ Y = removed G (A ∪ B) := by
    ext e
    simp [X,Y,removed,ConeMass.masked]
    tauto
  have hs : S = univ \ removed G (A ∪ B) := by rw [←hu]
  have hm' : (∑ e ∈ Y\X, ∑ f ∈ X\Y, edgeCost c (d e f)) ≤
      ∑ e ∈ Y, ∑ f ∈ X, edgeCost c (d e f) := by
    apply le_trans (sum_le_sum (s:=Y\X) (fun e _ =>
      sum_le_sum_of_subset_of_nonneg (show X\Y ⊆ X from sdiff_subset)
      (f:=fun f => edgeCost c (d e f)) (fun f _ _ => (edgeCost_pos _ _).le)))
    exact sum_le_sum_of_subset_of_nonneg sdiff_subset (fun _ _ _ =>
      sum_nonneg fun _ _ => (edgeCost_pos _ _).le)
  rw [he,all_on,hb,ha,hs,log_remove,log_remove,log_remove,prod_union hab,
    log_mul (prod_pos (fun _ _ => cosh_pos _)).ne' (prod_pos (fun _ _ => cosh_pos _)).ne'] at hm
  have hv (D) : 0 < ConeMass.tau G D := by
    rw [ConeMass.tau,←ConeMass.cut_eq]
    exact div_pos (Graph.Z_pos _) G.Z_pos
  have hl (D) : log (ConeMass.tau G D) = log (ConeMass.cutGraph G D).Z - log G.Z := by
    rw [ConeMass.tau,←ConeMass.cut_eq,log_div (Graph.Z_pos _).ne' G.Z_pos.ne']
  apply (log_le_log_iff (hv _) (mul_pos (mul_pos (hv _) (hv _)) (exp_pos _))).mp
  rw [log_mul (mul_pos (hv _) (hv _)).ne' (exp_pos _).ne',
    log_mul (hv _).ne' (hv _).ne',log_exp,hl,hl,hl]
  exact by linarith only [hm,hm']

end FieldParity.Local.Zero.Screen
#print axioms FieldParity.Local.Zero.Screen.log_gain
#print axioms FieldParity.Local.Zero.Screen.mixed
#print axioms FieldParity.Local.Zero.Screen.deletion
#print axioms FieldParity.Local.Zero.Screen.delete_two

end
/-! Uniform comparison of the physical bulk deletion ratios across a cut. -/
noncomputable section
namespace FieldParity.Local.Zero.Screen
open IsingCover Finset Real Filter Topology IsingWind.Flat TilePressure
open Slabs (removed pick gap picked gap_valid shared_edge charge cube_degree)
open scoped Classical
variable {κ h c : ℝ}

def kernel (c : ℝ) (s i : ℤ) := ConeMass.kernel c (i-s)

theorem kernel_pos (c : ℝ) (s i : ℤ) : 0 < kernel c s i := exp_pos _

theorem kernel_cost (hc : 0 ≤ c) {a b s : ℤ} (ha : a ≤ s) (hb : s < b) :
    edgeCost c (b-a-2).toNat ≤ (2 * exp (1+c)) * kernel c s b * kernel c s a := by
  unfold edgeCost kernel ConeMass.kernel
  rw [mul_assoc,mul_assoc,←exp_add,←exp_add]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply exp_le_exp.mpr
  have ht₁ : (a:ℝ) ≤ s := by exact_mod_cast ha
  have ht₂ : (s:ℝ) ≤ b := by exact_mod_cast hb.le
  rw [Int.cast_sub,Int.cast_sub,abs_of_nonneg (sub_nonneg.mpr ht₂),
    abs_of_nonpos (sub_nonpos.mpr ht₁)]
  have hs : (b:ℝ) - a - 2 ≤ ((b-a-2).toNat:ℝ) := by exact_mod_cast (Int.self_le_toNat (b-a-2))
  linarith [mul_le_mul_of_nonneg_right hs hc]


variable {V E : Type} [DecidableEq V] [Fintype E]
  {G : Graph V E} {A B : Finset V} {s : ℤ} {p : V → ℤ}

def chargeAt (G : Graph V E) (p : V → ℤ) (A : Finset V) (c : ℝ) (s : ℤ) :=
  ∑ e ∈ removed G A, kernel c s (p (pick G A e))

theorem double (hc : 0 ≤ c) (G : Graph V E) (ha : ∀ v ∈ A, p v ≤ s)
    (hb : ∀ v ∈ B, s < p v) :
    (∑ e ∈ removed G B, ∑ f ∈ removed G A, edgeCost c (gap G p A B e f)) ≤
      (2 * exp (1+c)) * chargeAt G p B c s * chargeAt G p A c s := by
  unfold chargeAt
  rw [mul_sum _ _ (2 * exp (1+c)),sum_mul]
  apply sum_le_sum
  intro e he
  rw [mul_sum]
  exact sum_le_sum fun f hf => kernel_cost hc (ha _ (picked hf)) (hb _ (picked he))

def loss (κ c D : ℝ) := κ*D + (2 * exp (1+c)) * D * D

variable [Fintype V] [DecidableEq E]

theorem seam (hctrl : ∀ R, Control (onSet G R) c) (hk : ∀ e, 0 ≤ G.K e) (hk' : ∀ e, G.K e ≤ κ)
    (hk₀ : 0 ≤ κ) (hc : 0 ≤ c) (hh : ∀ v, 0 ≤ G.h v)
    (hp : Height G p) (ha : ∀ v ∈ A, p v ≤ s) (hb : ∀ v ∈ B, s < p v)
    {L : ℝ} (hla : chargeAt G p A c s ≤ L) (hlb : chargeAt G p B c s ≤ L) :
    ConeMass.tau G (A ∪ B) ≤ ConeMass.tau G A * ConeMass.tau G B * exp (loss κ c L) := by
  have hd : Disjoint A B := disjoint_left.mpr fun v hv hw => (hb v hw).not_ge (ha _ hv)
  apply (delete_two hctrl hk hh A B hd _ (fun _ he _ hf => gap_valid hp he hf)).trans
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (ConeMass.tau_nonneg _ _) (ConeMass.tau_nonneg _ _))
  apply exp_le_exp.mpr
  have hn (D) : 0 ≤ chargeAt G p D c s := sum_nonneg fun _ _ => (kernel_pos ..).le
  have hl := (hn A).trans hla
  unfold loss
  apply add_le_add
  · apply le_trans _ (mul_le_mul_of_nonneg_left hla hk₀)
    unfold chargeAt
    rw [mul_sum]
    apply le_trans (b:=∑ e ∈ removed G A ∩ removed G B, κ * kernel c s (p (pick G A e)))
    · apply sum_le_sum
      intro e he
      simpa [shared_edge hp ha hb he,kernel,ConeMass.kernel] using hk' e
    exact sum_le_sum_of_subset_of_nonneg inter_subset_left
      (fun _ _ _ => mul_nonneg hk₀ (kernel_pos ..).le)
  apply (double hc G ha hb).trans
  exact mul_le_mul (mul_le_mul_of_nonneg_left hlb (by positivity)) hla (hn A) (by positivity)

def profile (c : ℝ) (D : Finset Cubic) (s : ℤ) := ∑ v ∈ D, kernel c s (v 0)

theorem profile_mono (c : ℝ) {A B : Finset Cubic} (ha : A ⊆ B) (s : ℤ) :
    profile c A s ≤ profile c B s :=
  sum_le_sum_of_subset_of_nonneg ha (fun _ _ _ => (kernel_pos ..).le)

theorem profile_control (κ h c : ℝ) (D Λ : Finset Cubic) (s : ℤ) :
    chargeAt (boxNet h (cubicK κ) Λ) (fun v => v.val 0) (D.subtype (· ∈ Λ)) c s ≤
      6 * profile c D s := by
  apply (charge (cube_degree κ h Λ) (D.subtype (· ∈ Λ))
    (fun v => kernel c s (v.val 0)) (fun _ => (kernel_pos ..).le)).trans
  norm_num only [Nat.cast_ofNat]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  let T := D.subtype (· ∈ Λ)
  have hi : Set.InjOn (@Subtype.val Cubic (· ∈ Λ)) (T:Set Λ) :=
    fun _ _ _ _ hv => Subtype.ext hv
  refine le_trans (le_of_eq (sum_image (f:=fun v : Cubic => kernel c s (v 0)) hi).symm) ?_
  exact profile_mono c (fun v hv => by
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hv
    exact mem_subtype.mp ha) s

theorem split_tau (ht : ∀ Ω, ∀ S, Control (onSet (boxNet h (cubicK κ) Ω) S) c)
    (hc : 0 ≤ c) (hk : 0 ≤ κ) (hh : 0 ≤ h) {A B : Finset Cubic} {s : ℤ} {L : ℝ}
    (ha : ∀ v ∈ A, v 0 ≤ s) (hb : ∀ v ∈ B, s < v 0)
    (hl : profile c (A ∪ B) s ≤ L) :
    tau κ h (A ∪ B) ≤ tau κ h A * tau κ h B * exp (loss κ c (6*L)) := by
  apply le_of_tendsto_of_tendsto (tau_tendsto hk hh _)
    (((tau_tendsto hk hh _).mul (tau_tendsto hk hh _)).mul_const _)
  filter_upwards with Λ
  let G := boxNet h (cubicK κ) Λ
  have hk' (e) : G.K e ≤ κ := by
    change cubicK κ e.1.val e.2.val ≤ κ
    unfold cubicK
    split <;> first | exact hk | exact le_rfl
  have h₀ (D) (hd : D ⊆ A ∪ B) := (profile_control κ h c D Λ s).trans
    (mul_le_mul_of_nonneg_left ((profile_mono c hd s).trans hl) (by norm_num))
  have he : (A ∪ B).subtype (· ∈ Λ) = A.subtype (· ∈ Λ) ∪ B.subtype (· ∈ Λ) := by
    ext; simp
  simp only [tauAt,he]
  exact seam (ht Λ) (fun _ => cubic_pos hk _ _) hk' hk hc (fun _ => hh)
    (Slabs.cube_height _ _ _) (fun v hv => ha _ (mem_subtype.mp hv))
    (fun v hv => hb _ (mem_subtype.mp hv)) (h₀ _ subset_union_left) (h₀ _ subset_union_right)

end FieldParity.Local.Zero.Screen
#print axioms FieldParity.Local.Zero.Screen.seam
#print axioms FieldParity.Local.Zero.Screen.split_tau
