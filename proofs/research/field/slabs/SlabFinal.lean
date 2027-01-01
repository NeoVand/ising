import SlabTilt

/-! Slab estimates for the physical cubic lattice. -/
noncomputable section
namespace FieldParity.Local.Slabs
open IsingCover Finset Real Filter Topology IsingWind.Flat TilePressure
open scoped Classical
variable {κ h : ℝ}


def base (κ h K L b δ : ℝ) (W d : ℕ) :=
  (b * ConeMass.Ksum δ ^ d) *
   (exp (2*κ)^W * (exp (loss κ h (6*L))^3)^2 * K^3)

theorem collapse (κ h m K L b δ n : ℝ) (W d r l : ℕ) :
    exp (δ*n) * (b^r * ConeMass.Ksum δ^(d*r)) * factor κ h m K L (W*r) l r (3*r)
      = 2 * (exp (δ*n) * base κ h K L b δ W d ^ r *
        (2 * exp (2*m) * exp (-(α h*l)))^r) := by
  unfold base factor overhead α
  rw [sub_eq_add_neg (2*m), exp_add]
  simp only [pow_mul,mul_pow]
  ring

theorem one_le_Ksum {δ : ℝ} (hd : 0 < δ) : 1 ≤ ConeMass.Ksum δ := by
  have hb := (ConeMass.summable hd).sum_le_tsum {0} (fun _ _ => (exp_pos _).le)
  simpa [ConeMass.Ksum,ConeMass.kernel] using hb

theorem base_pos {K L b δ : ℝ} (hK : 1 ≤ K) (hb : 0 < b) (hd : 0 < δ) (W d : ℕ) :
    0 < base κ h K L b δ W d := by
  have hp : 0 < ConeMass.Ksum δ := lt_of_lt_of_le zero_lt_one (one_le_Ksum hd)
  have hq : 0 < K := lt_of_lt_of_le zero_lt_one hK
  unfold base
  positivity

theorem scale (b m : ℝ) (hh : 0 < h) :
    ∃ l₀ : ℕ, ∀ l ≥ l₀, log b + log (2 * exp (2*m)) ≤ α h*l/2 := by
  have ha := α_pos hh
  obtain ⟨l₀,hl⟩ := exists_nat_gt ((log b + log (2 * exp (2*m))) * 2 / α h)
  refine ⟨l₀,fun l he => ?_⟩
  have hu : (l₀:ℝ) ≤ (l:ℝ) := Nat.cast_le.mpr he
  linarith only [(div_lt_iff₀ ha).mp (hl.trans_le hu)]


variable {I J D B : Type} [Fintype I] [LinearOrder I] [Fintype D] [Fintype B]
variable {K L b C : ℝ} {W d l k r : ℕ}

/-- A uniform positive-field exponential bound for every finite family
admitting the indicated cut records at the fixed scale l. -/
theorem exceptional (hk : 0 < κ) (hh : 0 < h) (hl : 0 ≤ L) (hK : 1 ≤ K)
    (hb : 0 < b) (hc : 0 < C) (F : Finset Pattern) (id : Pattern → J)
    (data : ∀ j ∈ F.image id, Nonempty (Record I (F.filter (fun p => id p = j)) h L K (W*r) l k r))
    (label : J → B) (code : J → D → ℤ)
    (hi : Set.InjOn (fun j => (label j,code j)) (F.image id))
    (hs : ∀ j ∈ F.image id, (∑ i, |(code j i:ℝ)|) ≤ C*k)
    (hI : Fintype.card I ≤ 3*r) (hB : (Fintype.card B:ℝ) ≤ b^r)
    (hD : Fintype.card D ≤ d*r) (hg : (k:ℝ) ≤ 128*l*r)
    (hbig : log (base κ h K L b (α h/(512*C)) W d) +
      log (2 * exp (2*axial hk hh.le)) ≤ α h*l/2) :
    exp (axial hk hh.le * k) * (∑ P ∈ F, P.weight κ h) ≤
       2 * exp (-(α h/512)*k) := by
  let δ := α h/(512*C)
  have ha := α_pos hh
  have hd : 0 < δ := by unfold δ; positivity
  have hK' := zero_le_one.trans hK
  have hu := records hk hh.le hl hK' F id data label code hi hd hs
  have hδ : δ*(C*k) ≤ α h*k/512 := by unfold δ; field_simp; exact le_rfl
  have hsum := one_le_Ksum hd
  have hp := zero_le_one.trans hsum
  have he := one_le_exp_iff.mpr (loss_nn hk.le h (show 0 ≤ 6*L by positivity))
  apply hu.trans
  apply le_trans _ ((collapse κ h (axial hk hh.le) K L b δ (C*k) W d r l).le.trans
    (mul_le_mul_of_nonneg_left (absorb ha hδ hg hbig (base_pos hK hb hd W d) (by positivity))
      (by norm_num)))
  unfold factor overhead
  gcongr

end FieldParity.Local.Slabs
#print axioms FieldParity.Local.Slabs.scale
#print axioms FieldParity.Local.Slabs.exceptional

