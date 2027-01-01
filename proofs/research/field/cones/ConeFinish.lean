import ConePorts

/-! Finite marked-contribution theorem. The nonlocal remainder now
requires a linearly large collection of disjoint slabs with a parity
crossing and a separate long component reaching a severed bond. -/
noncomputable section
open Finset IsingCover Real
open scoped Classical
namespace ConeMass
variable {V E : Type} [Fintype E] {H : Chart V (ℤ × ℤ)} {G : Graph V E}
  {a b : V} {k l A C : ℕ} {x : Mark V E} {t : ℤ} {J h c : ℝ}

structure Pair (I : Slab V) (G : Graph V E) (x : Mark V E) (A l : ℕ) (c : ℝ) : Prop where
  size : (I.body x).card ≤ A*(2*l)
  left : profile I.chart c x.1 I.lo ≤ A
  right : profile I.chart c x.1 I.hi ≤ A
  cut₁ : (cuts I.chart G x I.lo).card ≤ 2*A
  cut₂ : (cuts I.chart G x I.hi).card ≤ 2*A
  pieces : ∃ v ∈ I.body x, ∃ w ∈ I.body x,
    Slab.flux G x I.below (I.part G x v) = -1 ∧
    Slab.flux G x I.above (I.part G x v) = -1 ∧
    Disjoint (I.part G x w) (I.part G x v) ∧
    I.port G x (I.part G x w) ∧ l ≤ (I.part G x w).card

def extra (H : Chart V (ℤ × ℤ)) (G : Graph V E) (c : ℝ) (A l k : ℕ) (x : Mark V E) :=
  ∃ S : Finset ℤ, k ≤ 128*l*S.card ∧ Set.PairwiseDisjoint (S:Set ℤ) (window l) ∧
    ∀ t ∈ S, 0 < t-3*l ∧ t+3*l < (k:ℤ) ∧
    ∃ p ∈ Icc (t-3*l) (t-2*l), ∃ q ∈ Icc (t+2*l) (t+3*l),
      Pair ⟨H,p,q⟩ G x A l c

variable [DecidableEq V]
theorem extract (hb : Box H G) (ha : H.height a = 0) (hc : H.height b = (k:ℤ))
    (hx : Valid G {a,b} x) (hl : 2 ≤ l) (hf : uncommon H c A l k x.1) :
    extra H G c A l k x := by
  obtain ⟨S,hs,hd,hw⟩ := hf
  refine ⟨S,hs,hd,?_⟩
  intro t ht
  obtain ⟨ht₁,ht₂,had,hf⟩ := hw t ht
  obtain ⟨p,hp,hp'⟩ := had.left
  obtain ⟨q,hq,hq'⟩ := had.right
  refine ⟨ht₁,ht₂,p,hp,q,hq,?_⟩
  rw [mem_Icc] at hp hq
  let I : Slab V := ⟨H,p,q⟩
  have h₁ : I.below a := by change H.height a ≤ p; omega
  have h₂ : I.above b := by change q < H.height b; omega
  have hs : (I.body x).card ≤ A*(2*l) := by
    apply le_trans _ had.size
    apply card_le_card
    intro y hy
    obtain ⟨hy,h⟩ := mem_filter.mp hy
    change p < H.height y ∧ H.height y ≤ q at h
    exact mem_filter.mpr ⟨hy,mem_Icc.mpr (by omega)⟩
  refine ⟨hs,hp',hq',cut_count hb hx hp',cut_count hb hx hq',?_⟩
  obtain ⟨v,hv,hv₁,hv₂⟩ := Slab.crossing (I:=I) hb hx h₁ h₂ (show p < q by omega)
  have hn : ¬ I.within a := fun h => (not_lt.mpr h₁) h.1
  obtain ⟨w,hw,hs,hp,hl⟩ := Slab.other (I:=I) hb hx (mem_insert_self a _) hn
    hl hp.2 hq.1 hs hf v (mem_filter.mp hv).2
  exact ⟨v,hv,w,hw,hv₁,hv₂,hs,hp,hl⟩

open Chart

theorem reduction (h : ℝ) (hJ : 0 < J) (C : ℕ) (hc : 0 < c) :
    ∃ A : ℕ, 0 < A ∧ ∀ l : ℕ, 2 ≤ l →
    ∃ N : ℕ, 0 < N ∧ ∃ B : ℝ, 1 < B ∧
    ∀ {V E : Type} [Fintype E] [Fintype V] [DecidableEq V]
      (G : Graph V E) (H : Chart V (ℤ × ℤ)), Box H G →
      (∀ e, G.K e = J) → (∀ v, G.h v = h) →
      ∀ (k : ℕ) (a b : V), 2*N ≤ k → 8*l ≤ k → H.height a = 0 → H.height b = (k:ℤ) →
      mass G {a,b} (fun x => (points H B x.1).card ≤ k/N) ≤
        mass G {a,b} (fun x => C*k < x.1.card) +
        mass G {a,b} (fun x => x.1.card ≤ C*k ∧ extra H G c A l k x) +
        exp (-(log 2/(2*N))*k) * total G {a,b} := by
  obtain ⟨A,hA⟩ := exists_nat_gt (64*C*Ksum c)
  have hp : 0 ≤ Ksum c := tsum_nonneg fun _ => exp_nonneg _
  have ha : 0 < A := Nat.cast_pos.mp (lt_of_le_of_lt (by positivity) hA)
  refine ⟨A,ha,?_⟩
  intro l hl
  have hl' : 0 < l := by omega
  obtain ⟨N,hN,B,hB,hf⟩ := finite (L:=32*l) h hJ C (A*(2*l)) (by positivity)
  refine ⟨N,hN,B,hB,?_⟩
  intro V E _ _ _ G H hb hk hh k u v ht hd hu hv
  have hs := (windows hl' hd).2.1
  apply le_trans (hf G H hb hk hh k _ u v ht hs hu hv)
  have hK (e) : 0 ≤ G.K e := (hk e).symm ▸ hJ.le
  apply add_le_add (add_le_add le_rfl (event_subset hK ?_)) le_rfl
  intro x hx h
  exact ⟨h.1,extract hb hu hv hx hl (select hc ha hA.le hl' hd h.1 h.2)⟩

end ConeMass
#print axioms ConeMass.extract
#print axioms ConeMass.reduction
