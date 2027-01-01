import Geometry
import Diagonal
/-! Instantiate all four cover identities on periodic quotients. Deduce the
positive logarithmic discrepancy from the diagonal estimate and the two
pressure rates, with the averaging error derived from event estimates. -/
noncomputable section
open IsingCover IsingCover.Periodic IsingTower IsingGeometry IsingDiagonal
open Filter Topology

namespace IsingFinish
section Lattice
variable {A I : Type} [AddCommGroup A] [Fintype I] (s : Cell A) (u : Character s.Γ)
    (d : I → A) (J : I → ℝ) (h P cyl union D₀ D₁ : ℝ)
open scoped Classical

def box : Box := by
  letI := s.f
  letI := s.f1
  letI := s.f2
  letI : Fintype (A ⧸ u.kernel) := Fintype.ofEquiv _ u.encoding.symm
  exact { V := s.vol
          cube := s.p d J h
          long := (lattice u.kernel d J h).pressure
          fcc := (lattice s.a.kernel d J h).pressure
          mid := (lattice s.b.kernel d J h).pressure
          twice := s.p3 d J h
          cyl := cyl
          bulk := P
          axis := (lattice s.Γ d J h).prob (u.Winding d)
          total := s.q0 d J h
          union := union
          step0 := s.q1 d J h
          step1 := s.q2 d J h
          diag0 := D₀
          diag1 := D₁ }

theorem covers : (box s u d J h P cyl union D₀ D₁).Covers := by
  let := s.f
  let := s.f1
  let := s.f2
  let := s.f3
  let _ : Fintype (A ⧸ u.kernel) := Fintype.ofEquiv _ u.encoding.symm
  have pos : 0 < (Fintype.card (A ⧸ s.Γ) : ℝ) := by exact_mod_cast Fintype.card_pos
  have x := u.tower d J h
  have y := s.a.tower d J h
  have z := s.b.tower d J h
  have t := s.c.tower d J h
  rw [s.a.volume,Nat.cast_mul,Nat.cast_ofNat,show ∀ r : ℝ, 2*(r*2)=4*r by intro r; ring] at z
  rw [s.b.volume,s.a.volume,Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat,
    show ∀ r : ℝ, 2*(r*2*2)=8*r by intro r; ring] at t
  constructor <;> simp only [box,Cell.vol,Cell.p,Cell.p3,Cell.q0,Cell.q1,Cell.q2,cost]
  · rw [x,mul_div_cancel₀ _ (by positivity)]
  · rw [y,mul_div_cancel₀ _ (by positivity)]
  · rw [z,mul_div_cancel₀ _ (by positivity)]
  · rw [t,mul_div_cancel₀ _ (by positivity)]
end Lattice

lemma shrink {a b C : ℝ} (h : a < b) :
    ∀ᶠ n : ℕ in atTop, C * scale b n ≤ scale a n := by
  simpa using absorb (C:=C) h 0

lemma perturb {x y : ℕ → ℝ} {d η C : ℝ} (hr : Rate x d) (ha : 0 < η)
    (h : ∀ᶠ n in atTop, |x n-y n| ≤ C * scale (d+η) n) : Rate y d := by
  constructor
  · intro a ad
    obtain ⟨b,ab,bd⟩ := exists_between ad
    filter_upwards [h,hr.1 b bd,shrink (C:=C) (by linarith : b < d+η),
      shrink (C:=2) ab] with n e p q r
    linarith [(abs_le.mp e).1]
  · intro b db
    obtain ⟨a,da,ab⟩ := exists_between (lt_min db (by linarith : d < d+η))
    obtain ⟨ab,ae⟩ := lt_min_iff.mp ab
    filter_upwards [h,hr.2 a da,shrink (C:=2*C) ae,shrink (C:=2) ab] with n e p q r
    linarith [(abs_le.mp e).2]


lemma triple {x : ℕ → ℝ} {d : ℝ} (hr : Rate x d) : Rate (fun n => 3*x n) d := by
  constructor
  · intro a ad
    obtain ⟨b,ab,bd⟩ := exists_between ad
    filter_upwards [hr.1 b bd,shrink (C:=3) ab] with n h u
    linarith
  · intro b db
    filter_upwards [hr.2 b db] with n h
    linarith [scale_pos b n]

def discrepancy (x : Box) := (x.cube-x.long)/(x.cube-x.bulk)-1/3

theorem relative {x : ℕ → Box} {m d η C : ℝ} {e : ℕ → ℝ}
    (hc : Rate (fun n => (x n).cube - (x n).bulk) m)
    (hf : Rate (fun n => (x n).fcc - (x n).bulk) d)
    (ha : 0 < η)
    (hi : ∀ᶠ n in atTop, (x n).Inputs (e n))
    (hv : ∀ᶠ n in atTop, 1 ≤ (x n).V)
    (err : ∀ᶠ n in atTop, e n ≤ C * scale (d+η) n) :
    (∀ᶠ n in atTop, (x n).hat < (x n).bulk ∧ 0 < discrepancy (x n)) ∧
    Tendsto (fun n : ℕ => -Real.log (discrepancy (x n))/n) atTop (𝓝 (d-m)) := by
  have hy : Rate (fun n => (x n).bulk - (x n).hat) d := by
    apply perturb (C:=10*C) hf ha
    filter_upwards [hi,hv,err] with n i v r
    have h := (Box.cancellation i).trans
      (div_le_self (mul_nonneg (by norm_num) (Box.nonneg i)) v)
    unfold Box.avg at h
    rw [abs_le]
    constructor <;> linarith [(abs_le.mp h).1,(abs_le.mp h).2]
  have pos : ∀ᶠ n in atTop,
      0 < (x n).bulk - (x n).hat ∧ 0 < (x n).cube - (x n).bulk := by
    filter_upwards [hy.2 (d+1) (by linarith), hc.2 (m+1) (by linarith)] with n u v
    exact ⟨(scale_pos _ _).trans_le u, (scale_pos _ _).trans_le v⟩
  constructor
  · filter_upwards [pos] with n h
    rw [discrepancy,Box.discrepancy (sub_pos.mp h.2)]
    exact ⟨sub_pos.mp h.1,div_pos h.1 (mul_pos (by norm_num) h.2)⟩
  · apply (hy.limit.sub (triple hc).limit).congr'
    filter_upwards [pos] with n h
    simp only [discrepancy,Box.discrepancy (sub_pos.mp h.2),
      Real.log_div h.1.ne' (mul_pos (by norm_num : (0:ℝ)<3) h.2).ne']
    ring

end IsingFinish
#print axioms IsingFinish.covers
#print axioms IsingFinish.shrink
#print axioms IsingFinish.perturb
#print axioms IsingFinish.triple
#print axioms IsingFinish.relative

