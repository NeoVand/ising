import SpinLimit
import Mathlib.Algebra.Group.Fin.Basic
open Finset IsingBand
noncomputable section
namespace Spin

/-! # Character sectors of the singleton projection

In uncentered coordinates, the projection of a monomial indexed by A
is p^(|A|-1) times the sum of its singleton variables. -/

variable {T : Type} [Fintype T] [DecidableEq T] [AddCommGroup T]

def shift (x : T) : Equiv.Perm (Idx T) :=
  (Equiv.finsetCongr (Equiv.addLeft x)).subtypeEquiv (by
    intro A
    change A ≠ ∅ ↔ A.map (Equiv.addLeft x).toEmbedding ≠ ∅
    rw [Ne, Ne, map_eq_empty])

omit [Fintype T] [DecidableEq T] in
theorem shift_support (x : T) (i : Idx T) : x ∈ (shift x i).1 ↔ 0 ∈ i.1 := by
  change x ∈ i.1.map (Equiv.addLeft x).toEmbedding ↔ _
  simp [mem_map_equiv]

omit [Fintype T] [DecidableEq T] in
theorem shift_card (x : T) (i : Idx T) : (shift x i).1.card = i.1.card :=
  card_map _

def wave (χ : T → ℂ) := ∑ t, χ t • pack (single t)

omit [AddCommGroup T] in
theorem wave_fixed (χ : T → ℂ) (p : ℝ) : proj T p (wave χ) = wave χ := by
  unfold wave
  rw [map_sum]
  exact sum_congr rfl fun t _ => by rw [map_smul, proj_single]

theorem wave_ne {χ : T → ℂ} (hc : χ 0 = 1) : wave χ ≠ 0 := by
  let j : Idx T := ⟨{0},singleton_ne_empty _⟩
  let pr := PiLp.projₗ 1 (𝕜 := ℂ) (fun _ : Idx T => ℂ) j
  have hh (i : T) : pr (pack (single i)) = if i = 0 then (4:ℂ) else 0 := by
    change (pack (hit ({i} : Finset T))) j = _
    let k : Idx T := ⟨{i},singleton_ne_empty _⟩
    change (pack (hit k.1)) j = _
    rw [pack_hit]
    have ht : k = j ↔ i = 0 := by simp [k,j]
    simp only [ht]
    simp [k,cost]
  intro he
  have hp := congrArg pr he
  rw [wave, map_sum, map_zero] at hp
  simp [hh, hc] at hp

def InSector (χ : T → ℂ) (x : Space T) :=
  ∀ t i, x (shift t i) = χ t * x i

def ampl (p : ℝ) (x : Space T) (i : Idx T) :=
  x i * ((cost i.1)⁻¹ : ℝ) * (p^(i.1.card - 1) : ℝ)

def singleCoeff (p : ℝ) (x : Space T) (t : T) : ℂ :=
  ∑ i : Idx T, if t ∈ i.1 then ampl p x i else 0

omit [AddCommGroup T] in
theorem project_as_sum (p : ℝ) (x : Space T) :
    proj T p x = ∑ t, singleCoeff p x t • pack (single t) := by
  rw [proj, op_apply]
  simp only [singleCoeff, sum_smul]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  have he : ∑ t, (if t ∈ i.1 then ampl p x i else 0) • pack (single t) =
      ∑ t ∈ i.1, ampl p x i • pack (single t) := by
    simp only [ite_smul, zero_smul, ← sum_filter]
    simp
  rw [he]
  unfold jet
  rw [map_smul, map_sum, smul_sum, smul_sum, smul_sum]
  refine sum_congr rfl fun t _ => ?_
  unfold ampl
  rw [mul_smul, mul_smul, Complex.coe_smul, Complex.coe_smul]

theorem singleCoeff_covariant {χ : T → ℂ} {x : Space T} (hx : InSector χ x)
    (p : ℝ) (t : T) : singleCoeff p x t = χ t * singleCoeff p x 0 := by
  unfold singleCoeff
  rw [← Equiv.sum_comp (shift t), mul_sum]
  refine sum_congr rfl fun i _ => ?_
  simp only [shift_support]
  by_cases h : 0 ∈ i.1
  · simp only [h, ite_true, ampl, cost, shift_card, hx t i, mul_assoc]
  · simp [h]

theorem singleton_line {χ : T → ℂ} {x : Space T} (hx : InSector χ x)
    (p : ℝ) : ∃ c : ℂ, proj T p x = c • wave χ := by
  refine ⟨singleCoeff p x 0, ?_⟩
  rw [project_as_sum, wave, smul_sum]
  exact sum_congr rfl fun t _ => by rw [singleCoeff_covariant hx, mul_comm, mul_smul]

def square (n : ℕ) [NeZero n] : Plane (Mom n) where
  adj i := ({i+(1,0), i-(1,0), i+(0,1), i-(0,1)} : Finset (Mom n)).erase i
  symm := by
    intro i j
    simp only [mem_erase, mem_insert, mem_singleton]
    have p (a : Mom n) : i = j+a ↔ j = i-a := by
      rw [eq_sub_iff_add_eq, eq_comm]
    have q (a : Mom n) : i = j-a ↔ j = i+a := by
      rw [eq_sub_iff_add_eq, eq_comm]
    rw [ne_comm, p, q, p, q]
    tauto
  loop := by intro i; exact notMem_erase _ _
  degree := by
    intro i
    refine card_erase_le.trans ((card_insert_le _ _).trans ?_)
    have ha := card_insert_le (i-(1,0)) ({i+(0,1),i-(0,1)} : Finset (Mom n))
    have hb := card_insert_le (i+(0,1)) ({i-(0,1)} : Finset (Mom n))
    rw [card_singleton] at hb
    omega
  width := by
    intro i
    refine card_erase_le.trans ((card_insert_le _ _).trans ?_)
    have ha := card_insert_le (i-(1,0)) ({i+(0,1),i-(0,1)} : Finset (Mom n))
    have hb := card_insert_le (i+(0,1)) ({i-(0,1)} : Finset (Mom n))
    rw [card_singleton] at hb
    omega


/-- A character-labeled eigensystem of the centered transition, including
the finite expansion of the spin wave. These are the linear algebra
inputs. No rank bound, gap, nonzero overlap or conditioning bound enters. -/
structure Decomposition {n : ℕ} [NeZero n] (S : Spectrum n)
    (A : Space (Mom n) →ₗ[ℂ] Space (Mom n)) where
  χ : Mom n → Mom n → ℂ
  unit : ∀ q, χ q 0 = 1
  vec : S.Mode → Space (Mom n)
  nonzero : ∀ i ∈ S.modes, vec i ≠ 0
  pair : ∀ i ∈ S.modes, ∀ j ∈ S.modes, ∀ z : ℂ, vec i = z • vec j → i = j
  eig : ∀ i ∈ S.modes, A (vec i) = S.val i • vec i
  sector : ∀ i ∈ S.modes, InSector (χ (S.mom i)) (vec i)
  expansion : ∀ q, ∃ c : S.Mode → ℂ,
    wave (χ q) = ∑ i ∈ S.modes with S.mom i = q, c i • vec i

variable {n : ℕ} [NeZero n]

theorem layer_separation {S : Spectrum n} {A : Space (Mom n) →ₗ[ℂ] Space (Mom n)}
    (D : Decomposition S A) {p u z : ℝ} (hr : Regime p u z)
    (H : Perturbs A (proj (Mom n) p) (lead p u z) (err p u z)) :
    Separated S (lead p u z) (err p u z) :=
  separated_band S H (by linarith [H.nonneg, hr.strict]) D.vec
    (fun q => wave (D.χ q)) D.nonzero D.pair D.eig
    (fun i hi => singleton_line (D.sector i hi) p)
    (fun q => wave_fixed (D.χ q) p) (fun q => wave_ne (D.unit q)) D.expansion

/-- The finite periodic layer uses its four distinct neighbors at n ≥ 3.
We give a positive Perron vector and a uniform conclusion for any
character decomposition of its normalized transition. -/
theorem square_band (n : ℕ) [NeZero n] {p u z : ℝ} (hr : Regime p u z) :
    ∃ (v : Fn (Mom n)) (lam : ℝ),
      (∀ x, 0 < v x) ∧ v ∅ = 1 ∧ 0 < lam ∧
      (∀ x, evolve (matrix (square n) u z) v x = lam * v x) ∧
      (∀ (S : Spectrum n), Decomposition S (transition (matrix (square n) u z) v) →
        Separated S (lead p u z) (err p u z)) := by
  obtain ⟨v,lam,hv,h0,hp,he,_,H⟩ := cylinder_transfer (square n) hr
  exact ⟨v,lam,hv,h0,hp,he,fun _ D => layer_separation D hr H⟩

end Spin

#print axioms Spin.shift_support
#print axioms Spin.shift_card
#print axioms Spin.wave_fixed
#print axioms Spin.wave_ne
#print axioms Spin.project_as_sum
#print axioms Spin.singleCoeff_covariant
#print axioms Spin.singleton_line
#print axioms Spin.layer_separation
#print axioms Spin.square_band
