import RenewBook

/-! Central reflection of individual letters gives centering at every
height even though an entire linked block may have long memory. -/
noncomputable section
open Finset Real IsingBand WindingBand IsingCyclic Filter Topology
open scoped Classical
namespace FieldParity.Local.Renew
variable {p : Pole.Law} {a c m κ h : ℝ}
variable {A : Type} {B : ℕ} (E : Alphabet A B)
namespace Alphabet

structure Reflection where
  swap : A → A
  inv : Function.Involutive swap
  height : ∀ x, E.height (swap x) = E.height x
  shift : ∀ x, E.shift (swap x) = -E.shift x
  loss : ∀ w x, E.ψ (w.map swap) (swap x) = E.ψ w x

namespace Reflection
variable {E} (R : E.Reflection)

def turn (x : A × ℕ) := (R.swap x.1, x.2)

theorem twice (w : List (A × ℕ)) : (w.map R.turn).map R.turn = w := by
  induction w with
  | nil => rfl
  | cons x w ih => simp [turn,R.inv x.1,ih]

theorem shift_word (w : List (A × ℕ)) :
    ((w.map R.turn).map E.disp).sum = -(w.map E.disp).sum := by
  induction w with
  | nil => simp
  | cons x w ih =>
    simp only [List.map_cons,List.sum_cons,ih,disp,turn,R.shift]
    abel

theorem fits (w : List (A × ℕ)) : Fits Prod.snd (w.map R.turn) ↔ Fits Prod.snd w := by
  simp [Fits,turn]

theorem count (w : List (A × ℕ)) : num Prod.snd (w.map R.turn) = num Prod.snd w := by
  simp only [num,List.length_map,← List.map_drop,R.fits]

theorem step_eq (w : List (A × ℕ)) (x : A × ℕ) :
    E.step (w.map R.turn) (R.turn x) = E.step w x := by
  have he : (w.map R.turn).map Prod.fst = (w.map Prod.fst).map R.swap := by
    rw [List.map_map,List.map_map]; rfl
  rw [step,step,he,← List.map_drop]
  have he' : E.ψ [] (R.swap x.1) = E.ψ [] x.1 := R.loss [] _
  simp only [turn,R.loss,he']

theorem run_eq (w h : List (A × ℕ)) :
    run Prod.snd E.step (h.map R.turn) (w.map R.turn) = run Prod.snd E.step h w := by
  induction w generalizing h with
  | nil => rfl
  | cons x w ih =>
    rw [List.map_cons,run,run,show h.map R.turn ++ [R.turn x] = (h++[x]).map R.turn
      by simp,ih]
    simp only [IsingCyclic.read,List.length_map,← List.map_drop]
    rw [R.step_eq]; rfl

theorem entry {w : List (A × ℕ)} {t : ℕ} {u : Offset}
    (hw : w ∈ E.entries 1 t u) : w.map R.turn ∈ E.entries 1 t (-u) := by
  obtain ⟨hf,hn,ht,hu,hp⟩ := E.entries_mem.mp hw
  have he : (w.map R.turn).map E.ht = w.map E.ht := by
    rw [List.map_map]
    simp [Function.comp_def,Alphabet.ht,turn,R.height]
  apply E.entries_mem.mpr
  refine ⟨(R.fits w).mpr hf,(R.count w).trans hn,by rw [he,ht],by rw [R.shift_word,hu],?_⟩
  exact hp.trans_eq (R.run_eq w []).symm

theorem symmetric (R : E.Reflection) (t : ℕ) (u : Offset) : (E.law t).coeff u = (E.law t).coeff (-u) := by
  rw [E.coeff,E.coeff]
  apply sum_bij (fun w _ => w.map R.turn)
  · exact fun _ hw => R.entry hw
  · intro w _ v _ he
    simpa only [R.twice] using congrArg (List.map R.turn) he
  · intro v hv
    exact ⟨v.map R.turn,by simpa using R.entry hv,R.twice v⟩
  · exact fun w _ => (R.run_eq w []).symm

theorem centered (R : E.Reflection) : Pole.Centered E.law := by
  intro d hd j
  have odd (u : Offset) : d (-u) = -d u := by
    rcases hd with rfl|rfl|rfl|rfl <;> simp
  have hs (u : Offset) (hu : u ∈ (E.law j).coeff.support) : -u ∈ (E.law j).coeff.support :=
    Finsupp.mem_support_iff.mpr (by rw [← R.symmetric]; exact Finsupp.mem_support_iff.mp hu)
  suffices h : (∑ u ∈ (E.law j).coeff.support, (E.law j).coeff u * d u) =
      -(∑ u ∈ (E.law j).coeff.support, (E.law j).coeff u * d u) by linarith
  rw [← sum_neg_distrib]
  apply sum_bij (fun u _ => -u) hs (fun _ _ _ _ he => neg_injective he)
    (fun u hu => ⟨-u,hs u hu,neg_neg u⟩)
  intro u _
  rw [← R.symmetric,odd,mul_neg,neg_neg]

end Reflection
end Alphabet
end FieldParity.Local.Renew
#print axioms FieldParity.Local.Renew.Alphabet.Reflection.centered
