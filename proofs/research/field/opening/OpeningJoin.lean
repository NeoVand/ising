import OpeningPatch

/-! An actual record of physical parity states, after excluding the
coarse and fine slab events. The two input normalizations may refer to
different graphs. The cone-poor target is constructed from the masks. -/
noncomputable section
open IsingCover IsingCover.Graph FieldParity Finset Real
open scoped Classical
namespace Opening

variable {V E X Y : Type*} [Fintype V] [Fintype E] [DecidableEq V]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [PseudoMetricSpace Y]

/-- The order of u and v follows the orientation of the seam bond.
u is the top mark, v the bottom. g records occupied seam positions only. -/
structure Packet (G : Graph V E) (f : Mask E) (p : V → X) (z : V → ℤ)
    (d : E → X) (P : AddSubgroup X) (t : V → Y)
    (w : X) (u v : V) (I : Finset (StateOn E))
    (τ σ : Finset V → ℝ) (n s : ℤ) (r γ B D L : ℝ) (k cap H W : ℕ) where
  g : Mask E
  count : (sites g).card ≤ H
  N : ℕ
  rho : ℝ
  positive : 0 ≤ rho
  tight : 3*N*rho ≤ r
  scale : Scales n s r γ B k
  blocked : Mask E
  seam : ∀ e, g e = true → blocked e = true
  vacant : ∀ b ∈ I, ∀ e, blocked e = true → g e = false → b e = none
  top : Frame G z blocked n u W
  bottom : Frame G z blocked n v W
  first : ∀ i, g i = true → top.contains (G.src i)
  last : ∀ i, g i = true → bottom.contains (G.dst i)
  levels : Levels G z n f
  chart : Chart p z
  centered : ‖w‖ = dist (t v) (t u)
  common : ∀ b ∈ I, ∀ d ∈ I, Same g b d
  agreed : ∀ b ∈ I, Agrees b f g
  marked : ∀ b ∈ I, ∃ (a : Config V E) (l : V), b = inside G a l ∧
    FieldParity.Empty G a ∧ Free G a l ∧ rep G a u = l ∧ flux G a f (mark G a l) ≠ 1
  fine : ∀ b ∈ I, Fine G z t n (body G b u) rho
  coarse : ∀ b ∈ I, Nonempty (Slabs G z t f (body G b u) v u rho r N)
  positions : ∀ b ∈ I, ∀ x ∈ body G b u, ‖p x‖ = dist (t v) (t x)
  grid : ∀ b ∈ I, Modulo G b f p w d P n
  small : ∀ b ∈ I, (body G b u).card ≤ cap
  exterior : ∀ b ∈ I, Exterior τ σ D L (body G b u)

variable {G : Graph V E} {f : Mask E} {p : V → X} {z : V → ℤ} {d : E → X}
    {P : AddSubgroup X} {t : V → Y} {w : X} {u v : V} {I : Finset (StateOn E)}
    {τ σ : Finset V → ℝ} {n s : ℤ} {r γ B D L κ : ℝ} {k cap H W : ℕ}

theorem Packet.patch (T : Packet G f p z d P t w u v I τ σ n s r γ B D L k cap H W) :
    ∃ h, (sites h).card ≤ 4*H*W ∧ Faces G (sites h) z n ∧ Separate T.blocked h ∧ Record G I T.g h u v := by
  obtain ⟨h,hh,hs,hf,ha,hr⟩ := face_mask T.top T.bottom T.first T.last
  refine ⟨h,hh.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ T.count)),
    hf,hs,fun e he => hs e (T.seam e he),ha,T.common,?_,?_,?_,fun b _ => hr b⟩
  · intro b hb
    obtain ⟨a,l,rfl,_,_,hu,_⟩ := T.marked b hb
    exact marked_spans hu
  · intro b hb
    obtain ⟨a,l,rfl,he,hv,_⟩ := T.marked b hb
    exact inside_closed he hv
  · intro b hb
    rw [← (T.agreed b hb).mask]
    obtain ⟨a,l,rfl,_,_,_,ho⟩ := T.marked b hb
    rwa [← inside_flux]

def bad (G : Graph V E) (f : Mask E) (p : V → X) (z : V → ℤ)
    (d : E → X) (w : X) (u : V) (I : Finset (StateOn E))
    (n : ℤ) (r γ B : ℝ) (k cap : ℕ) :=
  I.filter (fun b => ¬ Regular G b u f p z w d n r γ B k cap)

theorem Packet.charge (T : Packet G f p z d P t w u v I τ σ n s r γ B D L k cap H W)
    (hk : 0 < κ) (hL : 1 ≤ L) :
    (∑ b ∈ bad G f p z d w u I n r γ B k cap, weight G κ τ u b) ≤
      price κ^H * D^2 * (4 * price κ * L^2)^(4*H*W) *
      ∑ a ∈ target G u v T.blocked (fun C => (tips p z B C).card < k + 2*s.toNat), weight G κ σ u a := by
  obtain ⟨h,hh,hf,hsep,hr⟩ := T.patch
  let J := bad G f p z d w u I n r γ B k cap
  have hi : J ⊆ I := filter_subset _ _
  have hj : Record G J T.g h u v :=
    ⟨hr.separate,hr.anchor,fun b hb d hd => hr.common b (hi hb) d (hi hd),
      fun b hb => hr.spans b (hi hb),fun b hb => hr.closed b (hi hb),
      fun b hb => hr.flux b (hi hb),fun b hb => hr.paths b (hi hb)⟩
  have hn : ∀ b ∈ J, Narrow p w r (body G b u) := by
    intro b hb
    obtain ⟨S⟩ := T.coarse b (hi hb)
    exact S.narrow T.levels (T.fine b (hi hb)).thin T.positive T.tight
      T.centered (T.positions b (hi hb))
  have he := hj.exception hk hsep (fun b hb => T.vacant b (hi hb)) (fun b hb => T.exterior b (hi hb)) T.scale T.levels
    T.chart hf (fun b hb => T.agreed b (hi hb)) (fun b hb => T.grid b (hi hb)) hn
    (fun b hb => T.small b (hi hb)) (fun _ hb => (mem_filter.mp hb).2)
  have ha := price_ge hk
  have hb : 1 ≤ 4 * price κ * L^2 := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (by norm_num) ha) (one_le_pow₀ hL)
  apply he.trans
  apply mul_le_mul_of_nonneg_right _ (sum_nonneg fun b _ => weight_nonneg hk σ b)
  exact mul_le_mul (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ ha T.count) (sq_nonneg _))
    (pow_le_pow_right₀ hb hh) (pow_nonneg (zero_le_one.trans hb) _)
    (mul_nonneg (pow_nonneg (zero_le_one.trans ha) _) (sq_nonneg _))

end Opening
#print axioms Opening.Packet.patch
#print axioms Opening.Packet.charge
