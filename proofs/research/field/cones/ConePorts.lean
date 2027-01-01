import ConeFlux

/-! Bounded number of genuine occupied crossing bonds. Each orientation
is counted separately to permit both endpoint orders in the graph. -/
noncomputable section
open Finset IsingCover
open scoped Classical
namespace ConeMass
variable {V E : Type} {H : Chart V (ℤ × ℤ)} {G : Graph V E}
  {A : ℕ} {x : Mark V E} {t : ℤ} {M : Finset V} {c : ℝ}

theorem layer_size (hp : profile H c x.1 t ≤ (A:ℝ)) :
    (x.1.filter fun v => H.height v = t).card ≤ A := by
  have he := (sites H c x.1 0 t).trans
    (show charge H c x.1 0 t ≤ (A:ℝ) by simpa [charge,window] using hp)
  simpa [window] using he

theorem unit_up {v w : V} (h : Neighbor H v w) (hv : H.height v ≤ t) (hw : t < H.height w) :
    H.height v = t ∧ H.height w = t+1 ∧ H.xy v = H.xy w := by
  unfold Neighbor dist₁ at h
  have ha := abs_nonneg ((H.xy v).1 - (H.xy w).1)
  have hb := abs_nonneg ((H.xy v).2 - (H.xy w).2)
  have hi := le_abs_self (H.height w-H.height v)
  rw [abs_sub_comm (H.height w)] at hi
  have hx : |(H.xy v).1 - (H.xy w).1| = 0 := by omega
  have hy : |(H.xy v).2 - (H.xy w).2| = 0 := by omega
  refine ⟨by omega,by omega,Prod.ext ?_ ?_⟩
  · exact sub_eq_zero.mp (abs_eq_zero.mp hx)
  exact sub_eq_zero.mp (abs_eq_zero.mp hy)

theorem reverse {v w : V} (h : Neighbor H v w) : Neighbor H w v := by
  unfold Neighbor dist₁
  rw [abs_sub_comm (H.height w),abs_sub_comm (H.xy w).1,abs_sub_comm (H.xy w).2]
  exact h

variable [Fintype E]

def up (H : Chart V (ℤ × ℤ)) (x : Mark V E) (t : ℤ) (f g : E → V) :=
  univ.filter (fun e => occupied x.2 e ∧ H.height (f e) ≤ t ∧ t < H.height (g e))
def cuts (H : Chart V (ℤ × ℤ)) (G : Graph V E) (x : Mark V E) (t : ℤ) :=
  up H x t G.src G.dst ∪ up H x t G.dst G.src

theorem up_size (hp : profile H c x.1 t ≤ (A:ℝ)) {f g : E → V}
    (h : ∀ e, Neighbor H (f e) (g e)) (hinj : Function.Injective (fun e => (f e,g e)))
    (hf : ∀ e, occupied x.2 e → f e ∈ x.1) : (up H x t f g).card ≤ A := by
  have hstep (e) (he : e ∈ up H x t f g) := unit_up (h e)
    (mem_filter.mp he).2.2.1 (mem_filter.mp he).2.2.2
  have hi : Set.InjOn f (up H x t f g) := by
    intro e he i hi heq
    obtain ⟨_,ha,hb⟩ := hstep e he
    obtain ⟨_,hc,hd⟩ := hstep i hi
    apply hinj
    exact Prod.ext heq (H.inj (ha.trans hc.symm) (hb.symm.trans ((congrArg H.xy heq).trans hd)))
  rw [←card_image_of_injOn hi]
  apply le_trans _ (layer_size hp)
  apply card_le_card
  intro v hv
  obtain ⟨e,he,rfl⟩ := mem_image.mp hv
  exact mem_filter.mpr ⟨hf _ (mem_filter.mp he).2.1,(hstep _ he).1⟩

theorem cut_count (hb : Box H G) (hx : Valid G M x) (hp : profile H c x.1 t ≤ (A:ℝ)) :
    (cuts H G x t).card ≤ 2*A := by
  have hi : Function.Injective (fun e => (G.dst e,G.src e)) :=
    fun _ _ h => hb.simple (congrArg Prod.swap h)
  rw [two_mul]
  exact (card_union_le ..).trans (Nat.add_le_add
    (up_size hp hb.adjacent hb.simple fun _ h => (hx.contained _ h).1)
    (up_size hp (fun e => reverse (hb.adjacent e)) hi fun _ h => (hx.contained _ h).2))

end ConeMass
#print axioms ConeMass.cut_count
