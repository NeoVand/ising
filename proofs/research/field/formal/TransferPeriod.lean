import TransferGraph
import Link

open IsingCover IsingCover.Periodic IsingWind IsingWind.Flat IsingShort
noncomputable section
namespace TransferBridge

variable {m l n : ℕ} {Δ : AddSubgroup Cubic}

theorem scaled (hg : BoxPeriod Δ m l) (hn : 0 < n) :
    BoxPeriod (family Δ n) (m*n) (l*n) := by
  intro w
  rw [mem_family,size_eq hn]
  constructor
  · rintro ⟨v,hv,rfl⟩
    obtain ⟨⟨a,ha⟩,⟨b,hb⟩,⟨c,hc⟩⟩ := (hg v).mp hv
    simp only [Pi.smul_apply,nsmul_eq_mul,ha,hb,hc,Nat.cast_mul]
    exact ⟨⟨a,by ring⟩,⟨b,by ring⟩,⟨c,by ring⟩⟩
  · rintro ⟨⟨a,ha⟩,⟨b,hb⟩,⟨c,hc⟩⟩
    let v : Cubic := ![(m:ℤ)*a,(l:ℤ)*b,(l:ℤ)*c]
    refine ⟨v,(hg v).mpr ⟨⟨a,rfl⟩,⟨b,rfl⟩,⟨c,rfl⟩⟩,?_⟩
    ext i
    fin_cases i
    · change w 0 = (n • v) 0
      rw [ha,Pi.smul_apply,nsmul_eq_mul,Nat.cast_mul]
      change _ = (n:ℤ)*((m:ℤ)*a)
      ring
    · change w 1 = (n • v) 1
      rw [hb,Pi.smul_apply,nsmul_eq_mul,Nat.cast_mul]
      change _ = (n:ℤ)*((l:ℤ)*b)
      ring
    · change w 2 = (n • v) 2
      rw [hc,Pi.smul_apply,nsmul_eq_mul,Nat.cast_mul]
      change _ = (n:ℤ)*((l:ℤ)*c)
      ring

def rect (m l : ℕ) [NeZero m] [NeZero l] := (grid m l).ker

theorem rect_period (m l : ℕ) [NeZero m] [NeZero l] : BoxPeriod (rect m l) m l := by
  intro w
  simp [rect,AddMonoidHom.mem_ker,grid,mod_zero]

instance rect_index (m l : ℕ) [NeZero m] [NeZero l] : (rect m l).FiniteIndex := by
  obtain ⟨e,_⟩ := coords (rect_period m l)
  let := Fintype.ofEquiv _ e.symm.toEquiv
  constructor
  rw [AddSubgroup.index_eq_card,Nat.card_eq_fintype_card]
  exact Fintype.card_ne_zero

theorem cube_period (hn : 0 < n) : BoxPeriod (family ⊤ n) n n := by
  simpa only [one_mul] using scaled (Δ:=⊤) (m:=1) (l:=1) (by intro w; simp) hn

variable [NeZero n]

theorem cube (k h : ℝ) [Fintype (Cubic ⧸ family ⊤ n)] [DecidableEq (Cubic ⧸ family ⊤ n)]
    (hn : 3 ≤ n) :
    pressure (family ⊤ n) axis (fun _ => k) h = Spin.cubePressure n k h := by
  rw [box_pressure k h (cube_period (by omega)) hn,Spin.cubePressure]
  ring_nf

theorem long (k h : ℝ) [Fintype (Cubic ⧸ family (rect 2 1) n)]
    [DecidableEq (Cubic ⧸ family (rect 2 1) n)] (hn : 3 ≤ n) :
    pressure (family (rect 2 1) n) axis (fun _ => k) h = longPressure n k h := by
  have ht := scaled (rect_period 2 1) (by omega : 0 < n)
  rw [one_mul] at ht
  rw [box_pressure k h ht hn,longPressure]
  push_cast
  ring_nf

theorem wide (k h : ℝ) [Fintype (Cubic ⧸ family (rect 1 2) n)]
    [DecidableEq (Cubic ⧸ family (rect 1 2) n)] (hn : 3 ≤ n) :
    pressure (family (rect 1 2) n) axis (fun _ => k) h =
      Real.log (Spin.periodicZ (Spin.step (Spin.square (2*n)) k h) n) / (4*(n:ℝ)^3) := by
  have ht := scaled (rect_period 1 2) (by omega : 0 < n)
  rw [one_mul] at ht
  rw [box_pressure k h ht (by omega)]
  push_cast
  ring_nf

end TransferBridge
#print axioms TransferBridge.scaled
#print axioms TransferBridge.cube
#print axioms TransferBridge.long
#print axioms TransferBridge.wide
