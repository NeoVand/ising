import StrictJoint

/-! Preserve an exact displacement while gluing local open connections.
This strengthens the character version of WindRate. -/
open IsingCover IsingCover.Periodic IsingCost IsingWind Metric Filter TopologicalSpace IsingTower
open scoped Classical Topology
noncomputable section
namespace DiagonalStrict
section Local

variable {A B T J H : Type*} [NormedAddCommGroup A] [AddCommGroup B] [MetricSpace T]
  [AddCommGroup H] {Λ : AddSubgroup A} {Γ : AddSubgroup B} {D : Deck Λ T H}
  {ι : B →+ A} {d : J → B} {z : B ⧸ Γ → T} {K : J → ℝ} {h : ℝ} {r : ℝ}

theorem steps_mono (x y : B) : Monotone (fun ω => Steps Γ d ω x y) := by
  intro ω ω' h p
  induction p with
  | nil => exact .nil _
  | edge x i he => exact .edge _ _ (Bool.le_iff_imp.mp (h _) he)
  | rev _ ih => exact ih.rev
  | join _ _ ih ij => exact ih.join ij

theorem exact_lift (c : Character Γ)
    (hf : Faithful Γ ι D.m) (hz : ∀ x, z (proj Γ x) = D.Q.π (ι x))
    (hr : 0 < r) (hs : 3*r < D.m) (hm : ∀ i, ‖ι (d i)‖ ≤ r)
    {x y : B} (hy : ‖ι y-ι x‖ < r) {ω : Mask ((B ⧸ Γ) × J)}
    (hp : (lattice Γ d K h).Linked
      (ω ⊓ patch (lattice Γ d K h) z (proj Γ x) r) (proj Γ x) (proj Γ y)) :
    Steps Γ d ω x y := by
  let G := lattice Γ d K h
  let σ := ω ⊓ patch G z (proj Γ x) r
  obtain ⟨_,p⟩ := hp
  obtain ⟨b,q⟩ := p.relabel (c.seam d)
  obtain ⟨w,hw,walk,hsign⟩ := (c.lift_walk q).1 x rfl
  have hu : Deck.Sheets Λ {ι x} r := by
    rintro u (rfl : u = ι x) v (rfl : v = ι x) l hl
    simp only [sub_self,zero_sub,norm_neg] at hl
    by_contra hne
    linarith [D.systole l hne]
  have hv (w : B) (hw : dist (z (proj Γ w)) (z (proj Γ x)) < r) :
      Deck.InSheet Λ {ι x} r (ι w) := by
    rw [hz,hz] at hw
    exact D.in_sheet (mem_thickening_iff.mpr ⟨_,⟨ι x,rfl,rfl⟩,hw⟩)
  have he (b : B) (i : J) (he : σ (proj Γ b,i) = true) :
      Deck.InSheet Λ {ι x} r (ι b) ∧ Deck.InSheet Λ {ι x} r (ι (b+d i)) := by
    have he' := Bool.le_iff_imp.mp ((show σ ≤ patch G z (proj Γ x) r from inf_le_right) _) he
    simp only [patch,Graph.onDis,inside,G,lattice,Bool.and_eq_true,decide_eq_true_eq] at he'
    exact ⟨hv _ he'.1,hv _ (by rw [map_add]; exact he'.2)⟩
  obtain ⟨_,(rfl : _ = ι x),hw'⟩ := (hu.path hm he walk 0).mp
    (show Deck.CloseTo {ι x} r (ι x-(↑(0:Λ):A)) from ⟨_,rfl,by simp; exact hr⟩)
  simp only [AddSubgroup.coe_zero,sub_zero] at hw'
  have hwy := unique_lift hf hs hw' hy hw
  rw [hwy] at walk
  exact steps_mono x y (show σ ≤ ω from inf_le_left) walk

variable [Fintype (B ⧸ Γ)] [Fintype J] [DecidableEq (B ⧸ Γ)] [DecidableEq J]

theorem exact_lower (c : Character Γ)
    (hf : Faithful Γ ι D.m) (hz : ∀ x, z (proj Γ x) = D.Q.π (ι x))
    (hr : 0 < r) (hs : 3*r < D.m) (hm : ∀ i, ‖ι (d i)‖ ≤ r)
    (hK : ∀ e, 0 ≤ (lattice Γ d K h).K e) (ht : Tiny (lattice Γ d K h) z r)
    {a c₀ : ℝ} {n : ℕ} (ha : r ≤ a) (hb : 0 ≤ c₀)
    (hc : Short (lattice Γ d K h) z a c₀ n) {x y : B}
    (hy : ‖ι y-ι x‖ < r) (hne : x ≠ y) :
    (lattice Γ d K h).covariance (proj Γ x) (proj Γ y) / 2 -
      (Fintype.card (B ⧸ Γ):ℝ)^2 * c₀ * scale r n ≤ (lattice Γ d K h).prob (fun ω => Steps Γ d ω x y) := by
  have huv : proj Γ x ≠ proj Γ y :=
    fun he => hne (unique_lift hf hs (by simpa using hr : ‖ι x-ι x‖ < r) hy he)
  refine (confined _ _ _ _ hK ht hr ha hb hc huv).trans ?_
  apply (lattice Γ d K h).prob_mono hK
  intro ω hp
  exact exact_lift c hf hz hr hs hm hy hp

variable {v : B} {b : ℝ}

def ExactBlock (Γ : AddSubgroup B) [Fintype (B ⧸ Γ)] [DecidableEq (B ⧸ Γ)]
    (d : J → B) (K : J → ℝ) (h : ℝ) (v : B) (b : ℝ) (k : ℕ) :=
  ∀ x, scale b k ≤ (lattice Γ d K h).prob (fun ω => Steps Γ d ω x (x+k • v))

theorem ExactBlock.zero (hK : ∀ e, 0 ≤ (lattice Γ d K h).K e) :
    ExactBlock Γ d K h v b 0 := by
  intro x
  have hp : (lattice Γ d K h).prob (fun _ => True) = 1 :=
    (lattice Γ d K h).prob_univ
  simp only [zero_smul,add_zero,scale,Nat.cast_zero,mul_zero,Real.exp_zero]
  rw [← hp]
  apply (lattice Γ d K h).prob_mono hK
  exact fun _ _ => .nil _

theorem ExactBlock.add (hK : ∀ e, 0 ≤ (lattice Γ d K h).K e) (hh : 0 ≤ h)
    {k l : ℕ} (p : ExactBlock Γ d K h v b k) (q : ExactBlock Γ d K h v b l) :
    ExactBlock Γ d K h v b (k+l) := by
  intro x
  let y := x+k • v
  let w := y+l • v
  have he : x+(k+l) • v = w := by rw [add_smul,← add_assoc]
  rw [he,scale_add]
  refine (mul_le_mul (p x) (q y) (scale_pos _ _).le ((scale_pos _ _).le.trans (p x))).trans ?_
  exact ((lattice Γ d K h).increasing_events hK (fun _ => hh)
    (steps_mono x y) (steps_mono y w)).trans
    ((lattice Γ d K h).prob_mono hK fun _ h => h.1.join h.2)

theorem ExactBlock.repeat (hK : ∀ e, 0 ≤ (lattice Γ d K h).K e) (hh : 0 ≤ h)
    {k : ℕ} (p : ExactBlock Γ d K h v b k) (i : ℕ) :
    ExactBlock Γ d K h v b (i*k) := by
  induction i with
  | zero => rw [zero_mul]; exact ExactBlock.zero hK
  | succ i ih => rw [Nat.succ_mul]; exact ExactBlock.add hK hh ih p

end Local

variable {A B T J H : Type*} [NormedAddCommGroup A] [AddCommGroup B] [MetricSpace T]
  [AddCommGroup H] {Λ : AddSubgroup A} {D : Deck Λ T H}
  {Γ : ℕ → AddSubgroup B} {d : J → B} (M : Mesh D Γ d) (K : J → ℝ) (h : ℝ)
  [∀ n, Fintype (B ⧸ Γ n)] [Fintype J] [∀ n, DecidableEq (B ⧸ Γ n)] [DecidableEq J]
  {c : ∀ n, Character (Γ n)} {v : B} {a b L : ℝ}

theorem exact_block (hi : Analytic (Mesh.graphs Γ d K h) M.z a)
    (hf : ∀ᶠ n in atTop, Faithful (Γ n) (M.ι n) D.m)
    (ho : ∀ᶠ n in atTop, n • v ∈ Γ n ∧ (c n).bit (n • v) = true)
    (hv : Tendsto (fun n => M.ι n v) atTop (𝓝 0))
    (X : Axis Γ d K h v L) {k : ℕ} (hk : 0 < k) (hb : scale b k < X.F k) :
    ∀ᶠ n in atTop, ExactBlock (Γ n) d K h v b k := by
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
  refine le_trans ?_ (exact_lower (c n) hF (M.cohere n) hr hs hmesh hK ht
    (min_le_left _ _) hB hshort he hne)
  rw [map_add,covariance_shift]
  change y < (lattice (Γ n) d K h).covariance 0 (proj (Γ n) (k • v)) / 2 at hcorr
  have h₁ := (mul_le_mul_of_nonneg_right hu (scale_pos r n).le).trans hab
  linarith

theorem lower_winding (hi : Analytic (Mesh.graphs Γ d K h) M.z a) (hh : 0 ≤ h)
    (hf : ∀ᶠ n in atTop, Faithful (Γ n) (M.ι n) D.m)
    (ho : ∀ᶠ n in atTop, n • v ∈ Γ n ∧ (c n).bit (n • v) = true)
    (hv : Tendsto (fun n => M.ι n v) atTop (𝓝 0))
    (X : Axis Γ d K h v L) (hb : L < b) :
    ∀ᶠ n in atTop, scale b n ≤ (Mesh.graphs Γ d K h n).prob (fun ω => Steps (Γ n) d ω 0 (n • v)) := by
  obtain ⟨u,hu,hu'⟩ := exists_between hb
  obtain ⟨k,hk⟩ := eventually_atTop.mp (X.rate.2 u hu)
  let j := k+1
  have he (i : ℕ) (hi : j ≤ i) : scale b i < X.F i := by
    refine lt_of_lt_of_le ?_ (hk i (by unfold j at hi; omega))
    have hp : 0 < (i:ℝ) := by exact_mod_cast (show 0 < i by unfold j at hi; omega)
    exact Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_right (neg_lt_neg hu') hp)
  have hj : 0 < j := Nat.succ_pos _
  filter_upwards [exact_block M K h hi hf ho hv X hj (he j le_rfl),
    exact_block M K h hi hf ho hv X (Nat.succ_pos j) (he _ (Nat.le_succ _)),
    eventually_ge_atTop (j*j),ho,hi.ferromagnetic] with n hp hq hn ht hK
  have hfull : ExactBlock (Γ n) d K h v b n := by
    obtain ⟨i,l,heq⟩ := two_lengths hj hn
    have he : i*j + l*(j+1) = n := heq.symm
    exact he ▸ ExactBlock.add hK hh (ExactBlock.repeat hK hh hp i) (ExactBlock.repeat hK hh hq l)
  simpa using hfull 0

end DiagonalStrict
#print axioms DiagonalStrict.exact_lift
#print axioms DiagonalStrict.ExactBlock.add
#print axioms DiagonalStrict.lower_winding
