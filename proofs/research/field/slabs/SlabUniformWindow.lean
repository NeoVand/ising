import SlabUniform

/-! Exponential screening in arbitrary windows, with a size tail independent of h. -/
noncomputable section
namespace FieldParity.Local.Zero
open IsingCover IsingCover.Graph Finset Real Filter Topology IsingWind.Flat TilePressure
open scoped Classical
variable {c : ℝ}

def edgeCost (c : ℝ) (d : ℕ) := 2 * exp (1 - c*(d+1))

theorem edgeCost_pos (c : ℝ) (d : ℕ) : 0 < edgeCost c d := by
  unfold edgeCost
  positivity

section Response
variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] {G : Graph V E}

theorem response (ht : ∀ S, Control (onSet G S) c)
    (hk : ∀ i, 0 ≤ G.K i) (hh : ∀ v, 0 ≤ G.h v)
    (S T : Finset E) (A : Finset V) (d : E → ℕ)
    (hd : ∀ e ∈ T, Apart G A (foot G e) (d e)) :
    0 ≤ avg (onSet G (S ∪ T)) A - avg (onSet G S) A ∧
    avg (onSet G (S ∪ T)) A - avg (onSet G S) A ≤ ∑ e ∈ T, edgeCost c (d e) := by
  induction T using Finset.induction_on with
  | empty => simp
  | @insert e T he ih =>
    obtain ⟨hi,hj⟩ := ih (fun i hi => hd i (mem_insert_of_mem hi))
    rw [union_insert,Finset.sum_insert he]
    by_cases hc : e ∈ S ∪ T
    · rw [insert_eq_of_mem hc]
      exact ⟨hi,hj.trans (le_add_of_nonneg_left (edgeCost_pos _ _).le)⟩
    obtain ⟨ha,hb⟩ := increment G hk hh hc A
    have hx := (ht (S ∪ T)).mixing (onK G hk _) hh
      (apart_sub G (hd e (mem_insert_self _ _)) (S ∪ T))
    have hm : (foot G e).card ≤ 2 := by
      unfold foot
      split_ifs with hz <;> simp [hz]
    have hu : cov (onSet G (S ∪ T)) A (foot G e) ≤ edgeCost c (d e) :=
      hx.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hm) (exp_pos _).le)
    exact ⟨by linarith only [hi,ha],by linarith only [hj,hb,hu]⟩
end Response

section Screen
variable {V W : Type} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
  (e : V ↪ W) (h : ℝ) (k : V → V → ℝ) (l : W → W → ℝ)

theorem screen (ht : ∀ S, Control (onSet (net h l) S) c)
    (hp : 0 ≤ h) (hl : ∀ u v, 0 ≤ l u v)
    (hc : ∀ u v, l (e u) (e v) = k u v) (A : Finset V) {d : ℕ}
    (hd : ∀ i ∈ boundaryEdges e l, Apart (net h l) (A.map e) (foot (net h l) i) d) :
    0 ≤ avg (net h l) (A.map e) - avg (net h k) A ∧
    avg (net h l) (A.map e) - avg (net h k) A ≤ (boundaryEdges e l).card * edgeCost c d := by
  have hu := response ht (fun i => hl _ _) (fun _ => hp) (cut e)
    (boundaryEdges e l) (A.map e) (fun _ => d) hd
  rw [cut_avg e h k l hc]
  rwa [restore,sum_const,nsmul_eq_mul] at hu
end Screen

variable {U : Type} [DecidableEq U] (k : U → U → ℝ)
variable {Λ : Finset U}

theorem local_bulk {h : ℝ}
    (ht : ∀ Ω, Λ ⊆ Ω → ∀ S, Control (onSet (boxNet h k Ω) S) c)
    (hp : 0 ≤ h) (hk : ∀ x y, 0 ≤ k x y)
    {A : Finset U} (ha : A ⊆ Λ) {B : Finset (U × U)}
    (hb : ∀ i, edgeWindow k Λ i → i ∈ B) {p : U → ℤ}
    (hs : ∀ x y, k x y ≠ 0 → p x ≤ p y + 1 ∧ p y ≤ p x + 1)
    {d : ℕ} (hd : ∀ i, edgeWindow k Λ i → ∀ y ∈ A, p i.1 + d ≤ p y ∧ p i.2 + d ≤ p y) :
    0 ≤ bulk h k A - momentAt h k A Λ ∧
    bulk h k A - momentAt h k A Λ ≤ B.card * edgeCost c d := by
  apply isClosed_Icc.mem_of_tendsto ((limit h k hp hk A).sub_const _)
  filter_upwards [eventually_ge_atTop Λ] with Ω hL
  have hl : Λ ⊆ Ω := hL
  have ht := screen (inc hl) h (boxK k Λ) (boxK k Ω) (ht Ω hl) hp (fun u v => hk _ _)
    (fun _ _ => rfl) (A.subtype (· ∈ Λ)) (d:=d) (by
      rw [inc_sub ha hl]
      exact fun _ hi => window_apart k hl h hs hd hi)
  rw [inc_sub ha hl] at ht
  change 0 ≤ momentAt h k A Ω - _ ∧ momentAt h k A Ω - _ ≤ _
  rw [momentAt,momentAt,ite_eq_left (ha.trans hl),ite_eq_left ha]
  exact ⟨ht.1,ht.2.trans (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (window_count k hl hb)) (edgeCost_pos _ _).le)⟩

theorem cube_bound {κ h : ℝ}
    (ht : ∀ Ω, ∀ S, Control (onSet (boxNet h (cubicK κ) Ω) S) c)
    (hk : 0 ≤ κ) (hp : 0 ≤ h)
    {r d : ℕ} {A : Finset Cubic} (ha : ∀ y ∈ A, radius y + d ≤ r) :
    0 ≤ bulk h (cubicK κ) A - momentAt h (cubicK κ) A (cube r) ∧
    bulk h (cubicK κ) A - momentAt h (cubicK κ) A (cube r) ≤
      (faces r).card * edgeCost c d := by
  apply local_bulk _ (fun Ω _ => ht Ω) hp (cubic_pos hk) (fun y hy => (cube_mem r y).mpr (by have := ha y hy; omega))
    (faces_cover r) (p:=fun x => -radius x) (radius_step (κ:=κ))
  intro i hi y hy
  obtain ⟨hk',hn⟩ := hi
  rw [cube_mem,cube_mem] at hn
  have := ha y hy
  have hu := radius_step _ _ hk'
  omega

end FieldParity.Local.Zero
#print axioms FieldParity.Local.Zero.response
#print axioms FieldParity.Local.Zero.screen
#print axioms FieldParity.Local.Zero.local_bulk
#print axioms FieldParity.Local.Zero.cube_bound
