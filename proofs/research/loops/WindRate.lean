import WindBlocks
import WindSelect

/-!
# The exact winding exponent from fixed-distance local convergence

We take the block length k large but fixed *before* sending n to infinity.
Only the ordinary two-spin covariance on fixed displacements k v and
(k+1)v is needed for the lower estimate, in addition to the upper decay
used to discard escaping paths. No Ornstein-Zernike prefactor enters.
-/
open IsingCover IsingCover.Periodic IsingCost IsingTower Filter TopologicalSpace
open scoped Classical Topology
noncomputable section
namespace IsingWind

variable {A B T J H : Type*} [NormedAddCommGroup A] [AddCommGroup B] [MetricSpace T]
  [AddCommGroup H] {Λ : AddSubgroup A} {D : Deck Λ T H}
  {Γ : ℕ → AddSubgroup B} {d : J → B} (M : Mesh D Γ d) (K : J → ℝ) (h : ℝ)
  [∀ n, Fintype (B ⧸ Γ n)] [Fintype J] [∀ n, DecidableEq (B ⧸ Γ n)] [DecidableEq J]
  {c : ∀ n, Character (Γ n)} {v : B} {a b L : ℝ}

def origin (Γ : ℕ → AddSubgroup B) [∀ n, Fintype (B ⧸ Γ n)] [∀ n, DecidableEq (B ⧸ Γ n)]
    (d : J → B) (K : J → ℝ) (h : ℝ) (v : B) (k n : ℕ) :=
  (Mesh.graphs Γ d K h n).covariance 0 (proj (Γ n) (k • v)) / 2

omit [∀ n, Fintype (B ⧸ Γ n)] [∀ n, DecidableEq (B ⧸ Γ n)] in
/-- Odd periods for all large sizes rule out torsion for v. -/
theorem no_torsion (ho : ∀ᶠ n in atTop, n • v ∈ Γ n ∧ (c n).bit (n • v) = true)
    {k : ℕ} (hk : 0 < k) : k • v ≠ 0 := by
  intro he
  obtain ⟨N,hn⟩ := eventually_atTop.mp ho
  have ht := (hn (N*k) (Nat.le_mul_of_pos_right _ hk)).2
  rw [mul_smul,he,smul_zero,(c _).zero] at ht
  contradiction

/-- Local two-point data along a single direction. -/
structure Axis (Γ : ℕ → AddSubgroup B) [∀ n, Fintype (B ⧸ Γ n)] [∀ n, DecidableEq (B ⧸ Γ n)]
    (d : J → B) (K : J → ℝ) (h : ℝ) (v : B) (L : ℝ) where
  F : ℕ → ℝ
  localLimit : ∀ k : ℕ, 0 < k → Tendsto (origin Γ d K h v k) atTop (𝓝 (F k))
  rate : Rate F L

theorem fixed_block (hi : Analytic (Mesh.graphs Γ d K h) M.z a)
    (hf : ∀ᶠ n in atTop, Faithful (Γ n) (M.ι n) D.m)
    (ho : ∀ᶠ n in atTop, n • v ∈ Γ n ∧ (c n).bit (n • v) = true)
    (hv : Tendsto (fun n => M.ι n v) atTop (𝓝 0))
    (X : Axis Γ d K h v L) {k : ℕ} (hk : 0 < k) (hb : scale b k < X.F k) :
    ∀ᶠ n in atTop, Block (Γ n) d K h (c n) v b k := by
  let r := min a (D.m/4)
  have hr : 0 < r := lt_min hi.radius (by linarith [D.pos])
  have hs : 3*r < D.m := by linarith [show r ≤ D.m/4 from min_le_right _ _,D.pos]
  have hm : Tendsto (fun n => M.ι n (k • v)) atTop (𝓝 0) := by
    simpa only [map_nsmul,smul_zero] using hv.const_smul k
  obtain ⟨y,hy,hy'⟩ := exists_between hb
  obtain ⟨C,j,hc⟩ := hi.short
  filter_upwards [hf,hi.ferromagnetic,hc,M.tiny K h r hr,M.small r hr,
    (X.localLimit k hk).eventually (lt_mem_nhds hy'),
    hm.norm.eventually (gt_mem_nhds (by simpa using hr : ‖(0:A)‖ < r)),
    absorb (C:=C) (half_lt_self hr) j,
    (vanishes (half_pos hr)).eventually (gt_mem_nhds (sub_pos.mpr hy))] with
    n hF hK hn ht hmesh hcorr hdist hab hvan
  obtain ⟨B₀,hB,_,hu,hshort⟩ := hn
  intro x
  have he : ‖M.ι n (x+k • v)-M.ι n x‖ < r := by simpa [map_add] using hdist
  have hne : x ≠ x+k • v := by
    intro h'
    exact no_torsion ho hk (add_left_cancel (show x+k • v = x+0 by rw [← h',add_zero]))
  refine le_trans ?_ (signed_lower (c n) hF (M.cohere n) hr hs hmesh hK ht
    (min_le_left _ _) hB hshort he hne)
  rw [map_add,covariance_shift]
  change y < (lattice (Γ n) d K h).covariance 0 (proj (Γ n) (k • v)) / 2 at hcorr
  have h₁ := (mul_le_mul_of_nonneg_right hu (scale_pos r n).le).trans hab
  linarith

theorem lower (hi : Analytic (Mesh.graphs Γ d K h) M.z a) (hh : 0 ≤ h)
    (hf : ∀ᶠ n in atTop, Faithful (Γ n) (M.ι n) D.m)
    (ho : ∀ᶠ n in atTop, n • v ∈ Γ n ∧ (c n).bit (n • v) = true)
    (hv : Tendsto (fun n => M.ι n v) atTop (𝓝 0))
    (X : Axis Γ d K h v L) (hb : L < b) :
    ∀ᶠ n in atTop, scale b n ≤ probability Γ d K h c n := by
  obtain ⟨u,hu,hu'⟩ := exists_between hb
  obtain ⟨k,hk⟩ := eventually_atTop.mp (X.rate.2 u hu)
  let j := k+1
  have he (i : ℕ) (hi : j ≤ i) : scale b i < X.F i := by
    refine lt_of_lt_of_le ?_ (hk i (by unfold j at hi; omega))
    have hp : 0 < (i:ℝ) := by exact_mod_cast (show 0 < i by unfold j at hi; omega)
    exact Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_right (neg_lt_neg hu') hp)
  have hj : 0 < j := Nat.succ_pos _
  filter_upwards [fixed_block M K h hi hf ho hv X hj (he j le_rfl),
    fixed_block M K h hi hf ho hv X (Nat.succ_pos j) (he _ (Nat.le_succ _)),
    eventually_ge_atTop (j*j),ho,hi.ferromagnetic] with n hp hq hn ht hK
  exact Block.winds hK hh hj hn hp hq ht.1 ht.2

variable [CompactSpace T] [Fintype H] {P : Λ → Prop}

theorem signature (hi : Analytic (Mesh.graphs Γ d K h) M.z a) (hh : 0 ≤ h)
    (hf : ∀ᶠ n in atTop, Faithful (Γ n) (M.ι n) D.m)
    (hc : ∀ᶠ n in atTop, Matches D (M.ι n) (c n) P)
    {k : ℕ} (hk : Fintype.card H ≤ 2^k) (hm : ∀ t, P t → L ≤ ‖(t:A)‖)
    (ho : ∀ᶠ n in atTop, n • v ∈ Γ n ∧ (c n).bit (n • v) = true)
    (hv : Tendsto (fun n => M.ι n v) atTop (𝓝 0))
    (X : Axis Γ d K h v L) : Rate (probability Γ d K h c) L :=
  ⟨fun _ hb => upper M K h hi hc hk hm hb,fun _ hb => lower M K h hi hh hf ho hv X hb⟩

end IsingWind

#print axioms IsingWind.no_torsion
#print axioms IsingWind.fixed_block
#print axioms IsingWind.lower
#print axioms IsingWind.signature
