import ConeCage

/-! Finite boxes and Euclidean apertures. There are no surgery inputs,
exterior-ratio estimates, counting assumptions or putative candidate sets.
Two explicit large deviation events remain on the right. -/
noncomputable section
open Finset IsingCover Real
open scoped Classical
namespace ConeMass
variable {V E : Type} {H : Chart V (ℤ × ℤ)} {G : Graph V E}
  {a b : V} {k L R : ℕ} {S : Finset ℤ} {x : Mark V E}

def transverse (u v : ℤ × ℤ) := √(dist u.1 v.1 ^ 2 + dist u.2 v.2 ^ 2)

theorem transverse_range (u v : ℤ × ℤ) :
    dist u v ≤ transverse u v ∧ transverse u v ≤ 2 * dist u v := by
  have hu := dist_nonneg (x:=u.1) (y:=v.1)
  have hv := dist_nonneg (x:=u.2) (y:=v.2)
  rw [Prod.dist_eq,transverse]
  have h := Real.sq_sqrt (add_nonneg (sq_nonneg (dist u.1 v.1)) (sq_nonneg (dist u.2 v.2)))
  have ht := Real.sqrt_nonneg (dist u.1 v.1 ^ 2 + dist u.2 v.2 ^ 2)
  obtain hw|hw := le_total (dist u.1 v.1) (dist u.2 v.2)
  · rw [max_eq_right hw]
    constructor <;> nlinarith [sq_nonneg (dist u.1 v.1)]
  rw [max_eq_left hw]
  constructor <;> nlinarith [sq_nonneg (dist u.2 v.2)]

def points (H : Chart V (ℤ × ℤ)) (B : ℝ) (D : Finset V) := D.filter fun z =>
  ∀ v ∈ D, transverse (H.xy z) (H.xy v) ≤ B * H.dh z v

def thin (H : Chart V (ℤ × ℤ)) (R : ℕ) (D : Finset V) (t : ℤ) :=
  ∀ v ∈ D, ∀ w ∈ D, |H.height v - t| ≤ 1 → |H.height w - t| ≤ 1 →
    transverse (H.xy v) (H.xy w) ≤ (R:ℝ)

structure Spaced (S : Finset ℤ) (k : ℕ) : Prop where
  interior : ∀ i ∈ S, 0 < i ∧ i < (k:ℤ)
  gap : ∀ i ∈ S, ∀ j ∈ S, |i-j| ≤ 2 → i = j

variable [Fintype E] [DecidableEq V]

omit [DecidableEq V] in
theorem layers_full {A : Finset V} (hb : Box H G) (hx : Valid G A x)
    (ha : a ∈ A) (hc : b ∈ A) (t : ℤ) (ha' : H.height a ≤ t) (hc' : t ≤ H.height b) :
    ∃ v ∈ x.1, H.height v = t := by
  by_contra! h
  have hiff : ∀ u v, Path G (occupied x.2) u v → (H.height u < t ↔ H.height v < t) := by
    intro u v p
    induction p with
    | refl => rfl
    | step e he =>
      obtain ⟨hm,hn⟩ := hx.contained e he
      have h₁ := h _ hm
      have h₂ := h _ hn
      have hd := abs_le.mp (hb.height e)
      omega
    | symm _ ih => exact ih.symm
    | trans _ _ ha hb => exact ha.trans hb
  have hu := h a (hx.marks ha)
  have := hiff _ _ (hx.connected a (hx.marks ha) b (hx.marks hc))
  omega

theorem find_many (hb : Box H G) (ha : H.height a = 0) (hc : H.height b = (k:ℤ))
    (hx : Valid G {a,b} x) (hs : Spaced S k)
    (hf : k ≤ L*(S.filter (thin H R x.1)).card) :
    H.many G {a,b} x.1 R L k := by
  let T := S.filter (thin H R x.1)
  have full (i : ℤ) (hi : 0 ≤ i ∧ i ≤ (k:ℤ)) :=
    layers_full hb hx (show a ∈ ({a,b} : Finset V) by simp)
      (show b ∈ ({a,b} : Finset V) by simp) i (by omega) (by omega)
  have hT (i : ℤ) (hi : i ∈ T) := hs.interior _ (mem_filter.mp hi).1
  let : Nonempty V := ⟨a⟩
  choose! f hv he using (show ∀ i ∈ T, ∃ v ∈ x.1, H.height v = i from
    fun i hi => full i ⟨(hT i hi).1.le,(hT i hi).2.le⟩)
  have offset (t : ℤ) (v : V) (ht : t ∈ H.band v) : -(1:ℤ) ≤ t - H.height v ∧ t - H.height v ≤ 1 := by
    simp only [Chart.band,mem_insert,mem_singleton] at ht
    omega
  have hinj : Set.InjOn f T := by
    intro i hi j hj h
    exact (he i hi).symm.trans ((congrArg H.height h).trans (he j hj))
  refine ⟨T.image f,⟨⟨Nat.cast_nonneg _,?_,?_,?_⟩,?_,fun _ _ => hb.faces _ (Nat.cast_nonneg _),?_⟩⟩
  · intro z hz w hw u hu hu'
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hw
    have h₁ := offset _ _ hu
    have h₂ := offset _ _ hu'
    apply congrArg f (hs.gap _ (mem_filter.mp hi).1 _ (mem_filter.mp hj).1 ?_)
    rw [abs_le]
    rw [he i hi] at h₁
    rw [he j hj] at h₂
    omega
  · intro v h
    obtain ⟨i,hi,rfl⟩ := mem_image.mp h
    exact hv i hi
  · intro v h
    obtain ⟨i,hi,rfl⟩ := mem_image.mp h
    constructor
    · intro u hu
      have hh : H.height (f i) = i := he _ hi
      have hf := offset _ _ hu
      have := hT i hi
      exact full u (by omega)
    · intro w hw hm
      apply (transverse_range _ _).1.trans
      apply (mem_filter.mp hi).2 _ (hv _ hi) _ hw (by simp [he i hi])
      simpa [he i hi] using Chart.band_mem.mp hm
  · rwa [card_image_of_injOn hinj]
  rintro v hv' ⟨u,hu,heq⟩
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hu
  rw [he _ hi] at heq
  have := hT i hi
  rcases mem_insert.mp hv' with rfl | h
  · omega
  rw [mem_singleton.mp h] at heq
  omega

open Chart
omit [Fintype E] [DecidableEq V] in
theorem points_cmp (D : Finset V) (B : ℝ) : H.CP D B ⊆ points H (2*B) D := by
  intro z hz
  obtain ⟨hz,hz'⟩ := mem_filter.mp hz
  refine mem_filter.mpr ⟨hz,fun v hv => (transverse_range _ _).2.trans ?_⟩
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (hz' v hv) (by norm_num)

variable [Fintype V]

theorem event_subset (hK : ∀ e, 0 ≤ G.K e) {A : Finset V} {p q : Mark V E → Prop}
    (hp : ∀ x, Valid G A x → p x → q x) : mass G A p ≤ mass G A q := by
  unfold mass
  apply sum_le_sum_of_subset_of_nonneg
  · intro x hx
    obtain ⟨h₁,h₂,h₃⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨h₁,h₂,hp x h₂ h₃⟩
  exact fun x _ _ => weight_nonneg G hK x

theorem finite {J : ℝ} (h : ℝ) (hJ : 0 < J) (C R : ℕ) (hL : 0 < L) :
    ∃ N : ℕ, 0 < N ∧ ∃ B : ℝ, 1 < B ∧
    ∀ {V E : Type} [Fintype E] [Fintype V] [DecidableEq V]
      (G : Graph V E) (H : Chart V (ℤ × ℤ)), Box H G →
      (∀ e, G.K e = J) → (∀ v, G.h v = h) →
      ∀ (k : ℕ) (S : Finset ℤ) (a b : V), 2*N ≤ k → Spaced S k →
      H.height a = 0 → H.height b = (k:ℤ) →
      mass G {a,b} (fun x => (points H B x.1).card ≤ k/N) ≤
        mass G {a,b} (fun x => C*k < x.1.card) +
        mass G {a,b} (fun x => x.1.card ≤ C*k ∧ L*(S.filter (thin H R x.1)).card < k) +
        exp (-(log 2/(2*N))*k) * total G {a,b} := by
  obtain ⟨N,hN,B,hB,hf⟩ := density h hJ C hL (budget R) (Nat.cast_nonneg R)
  refine ⟨N,hN,2*B,by linarith,?_⟩
  intro V E _ _ _ G H hb hK hh k S a b hk hs ha hc
  have hK' (e) : 0 ≤ G.K e := (hK e).symm ▸ hJ.le
  apply le_trans (event_subset hK' ?_)
  apply le_trans (hf G H {a,b} hb.height hb.lip hK hh (hb.cost R) k hk)
  · apply add_le_add (add_le_add le_rfl (event_subset hK' ?_)) le_rfl
    intro x hx h
    exact ⟨h.1,lt_of_not_ge (fun ht => h.2 (find_many hb ha hc hx hs ht))⟩
  intro x _ h
  apply le_trans _ h
  apply card_le_card
  exact points_cmp _ _

end ConeMass
#print axioms ConeMass.layers_full
#print axioms ConeMass.find_many
#print axioms ConeMass.finite
