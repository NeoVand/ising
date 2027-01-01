import WindLocal

/-!
# Concatenating microscopic blocks

Two consecutive fixed lengths suffice to reach every large period n v.
Positive association gives the product bound at the level of the exact
finite Ising law. The local covariance input is needed only at the origin.
-/
open IsingCover IsingCover.Periodic IsingCost IsingTower Finset Filter
open scoped Classical
noncomputable section
namespace IsingWind

variable {B J : Type*} [AddCommGroup B] {Γ : AddSubgroup B} {d : J → B} {K : J → ℝ} {h : ℝ}

section Cov
variable [Fintype J]
  (Γ : AddSubgroup B) [Fintype (B ⧸ Γ)] (d : J → B) (K : J → ℝ) (h : ℝ)

/-- Reindex both the spins and the labeled bonds in the actual Gibbs sum. -/
theorem weight_shift (u : B ⧸ Γ) (s : Spin (B ⧸ Γ)) :
    (lattice Γ d K h).weight s =
      (lattice Γ d K h).weight (((Equiv.addLeft u).arrowCongr (Equiv.refl Bool)) s) := by
  let e := Equiv.addLeft u
  have he (v : B ⧸ Γ) : e v = u+v := rfl
  have hs (v : B ⧸ Γ) : (e.arrowCongr (Equiv.refl Bool)) s (e v) = s v := by simp
  unfold Graph.weight
  congr 1
  · apply Fintype.prod_equiv e
    intro v
    rw [hs]
    rfl
  · apply Fintype.prod_equiv (e.prodCongr (Equiv.refl J))
    rintro ⟨v,i⟩
    change interaction (K i) (s v) (s (v+proj Γ (d i))) =
      interaction (K i) ((e.arrowCongr (Equiv.refl Bool)) s (e v))
        ((e.arrowCongr (Equiv.refl Bool)) s (e v+proj Γ (d i)))
    rw [hs,he,add_assoc,← he,hs]

variable [DecidableEq (B ⧸ Γ)]

theorem moment_shift (u : B ⧸ Γ) (f g : Spin (B ⧸ Γ) → ℝ)
    (hs : ∀ s, f s = g (((Equiv.addLeft u).arrowCongr (Equiv.refl Bool)) s)) :
    (lattice Γ d K h).moment f = (lattice Γ d K h).moment g := by
  apply Fintype.sum_equiv ((Equiv.addLeft u).arrowCongr (Equiv.refl Bool))
  intro s
  rw [hs,weight_shift Γ d K h u s]

theorem covariance_shift (u v : B ⧸ Γ) :
    (lattice Γ d K h).covariance u (u+v) = (lattice Γ d K h).covariance 0 v := by
  let G := lattice Γ d K h
  have hm (x : B ⧸ Γ) : G.mean x = G.mean (u+x) := by
    unfold Graph.mean
    congr 1
    apply moment_shift Γ d K h u
    intro s
    simp
  have hz := hm 0
  rw [add_zero] at hz
  change G.covariance u (u+v) = G.covariance 0 v
  unfold Graph.covariance
  rw [hz,hm v]
  congr 2
  symm
  apply moment_shift Γ d K h u
  intro s
  simp

end Cov

theorem two_lengths {k n : ℕ} (hk : 0 < k) (hn : k*k ≤ n) :
    ∃ i j : ℕ, n = i*k + j*(k+1) := by
  have hr := Nat.mod_lt n hk
  have hq : k ≤ n/k := (Nat.le_div_iff_mul_le hk).mpr hn
  refine ⟨n/k - n%k,n%k,?_⟩
  rw [Nat.sub_mul,Nat.mul_add,Nat.mul_one]
  have hu := Nat.mul_le_mul_right k (hr.le.trans hq)
  have he := Nat.div_add_mod n k
  rw [Nat.mul_comm k] at he
  omega

theorem scale_add (b : ℝ) (m n : ℕ) : scale b (m+n) = scale b m * scale b n := by
  simp only [scale,Nat.cast_add,mul_add,Real.exp_add]

variable [Fintype (B ⧸ Γ)] [Fintype J] [DecidableEq (B ⧸ Γ)] [DecidableEq J]
  {c : Character Γ} {v : B} {b : ℝ}

def Block (Γ : AddSubgroup B) [Fintype (B ⧸ Γ)] [DecidableEq (B ⧸ Γ)]
    (d : J → B) (K : J → ℝ) (h : ℝ) (c : Character Γ) (v : B) (b : ℝ) (k : ℕ) :=
  ∀ x, scale b k ≤ signed Γ d K h c x (x+k • v)

theorem Block.zero (hK : ∀ e, 0 ≤ (lattice Γ d K h).K e) :
    Block Γ d K h c v b 0 := by
  intro x
  have hp : (lattice Γ d K h).prob (fun _ => True) = 1 :=
    (lattice Γ d K h).prob_univ
  simp only [zero_smul,add_zero,scale,Nat.cast_zero,mul_zero,Real.exp_zero,signed,Bool.xor_self]
  rw [← hp]
  apply (lattice Γ d K h).prob_mono hK
  exact fun _ _ => .nil _

theorem Block.add (hK : ∀ e, 0 ≤ (lattice Γ d K h).K e) (hh : 0 ≤ h)
    {k l : ℕ} (p : Block Γ d K h c v b k) (q : Block Γ d K h c v b l) :
    Block Γ d K h c v b (k+l) := by
  intro x
  let y := x+k • v
  let w := y+l • v
  have he : x+(k+l) • v = w := by rw [add_smul,← add_assoc]
  rw [he,scale_add]
  refine (mul_le_mul (p x) (q y) (scale_pos _ _).le ((scale_pos _ _).le.trans (p x))).trans ?_
  have ha := (lattice Γ d K h).path_join hK (fun _ => hh) (c.seam d)
    (proj Γ x) (proj Γ y) (proj Γ w) (xor (c.sheet x) (c.sheet y)) (xor (c.sheet y) (c.sheet w))
  have ht : xor (xor (c.sheet x) (c.sheet y)) (xor (c.sheet y) (c.sheet w)) =
      xor (c.sheet x) (c.sheet w) := by
    cases c.sheet x <;> cases c.sheet y <;> cases c.sheet w <;> rfl
  rw [ht] at ha
  exact ha

theorem Block.repeat (hK : ∀ e, 0 ≤ (lattice Γ d K h).K e) (hh : 0 ≤ h)
    {k : ℕ} (p : Block Γ d K h c v b k) (i : ℕ) :
    Block Γ d K h c v b (i*k) := by
  induction i with
  | zero => rw [zero_mul]; exact Block.zero hK
  | succ i ih => rw [Nat.succ_mul]; exact Block.add hK hh ih p

theorem Block.winds (hK : ∀ e, 0 ≤ (lattice Γ d K h).K e) (hh : 0 ≤ h)
    {k n : ℕ} (hk : 0 < k) (hn : k*k ≤ n)
    (p : Block Γ d K h c v b k) (q : Block Γ d K h c v b (k+1))
    (hv : n • v ∈ Γ) (hc : c.bit (n • v) = true) :
    scale b n ≤ (lattice Γ d K h).prob (c.Winding d) := by
  have ht : Block Γ d K h c v b n := by
    obtain ⟨i,j,he⟩ := two_lengths hk hn
    rw [he]
    exact Block.add hK hh (Block.repeat hK hh p i) (Block.repeat hK hh q j)
  have hx := ht 0
  unfold signed at hx
  rw [map_add,(proj_zero Γ).mpr hv,add_zero,c.period hv,hc] at hx
  rw [show xor (c.sheet 0) (xor (c.sheet 0) true) = true by cases c.sheet 0 <;> rfl] at hx
  refine hx.trans ?_
  apply (lattice Γ d K h).prob_mono hK
  exact fun _ hw => (c.winding_iff d K h _).mpr ⟨_,hw⟩

end IsingWind

#print axioms IsingWind.weight_shift
#print axioms IsingWind.moment_shift
#print axioms IsingWind.covariance_shift
#print axioms IsingWind.two_lengths
#print axioms IsingWind.Block.zero
#print axioms IsingWind.Block.add
#print axioms IsingWind.Block.repeat
#print axioms IsingWind.Block.winds
