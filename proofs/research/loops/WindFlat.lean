import WindNorm
import Mathlib.Analysis.Normed.Group.Quotient

/-!
# The actual flat torus and the scaled periodic graphs

Scale a lattice embedding by 1/n and use the normed additive quotient
of its ambient real space. An index-zero convention keeps all lattice
subgroups finite-index without affecting any tail statement.
-/

open IsingCover.Periodic IsingCost Filter
open scoped Classical Topology
noncomputable section
namespace IsingWind.Flat

universe u
variable {A : Type u} {B J : Type*} [NormedAddCommGroup A] [AddCommGroup B]

def binary {Λ : AddSubgroup A} (c : Character Λ) : Λ →+ ZMod 2 where
  toFun t := if c.bit t then 1 else 0
  map_zero' := by simp [c.zero]
  map_add' := by
    intro x y
    simp only [AddSubgroup.coe_add,c.add x.2 y.2]
    cases c.bit x <;> cases c.bit y <;> decide

theorem binary_ne {Λ : AddSubgroup A} (c : Character Λ) (t : Λ) :
    binary c t ≠ 0 ↔ c.bit t = true := by
  simp [binary]

variable {Λ : AddSubgroup A} [IsClosed (Λ : Set A)]

structure Cell (Λ : AddSubgroup A) where
  m : ℝ
  pos : 0 < m
  systole : ∀ t : Λ, t ≠ 0 → m ≤ ‖(t:A)‖

def quotient (Λ : AddSubgroup A) [IsClosed (Λ : Set A)] : Projection Λ (A ⧸ Λ) where
  π := proj Λ
  periodic := by
    intro x l
    rw [map_add,(proj_zero Λ).mpr l.2,add_zero]
  short := by
    intro x y
    rw [dist_eq_norm,← map_sub]
    exact QuotientAddGroup.norm_mk_le_norm

theorem approx (x y : A) (b : ℝ)
    (h : dist ((quotient Λ).π x) ((quotient Λ).π y) < b) :
    ∃ l : Λ, ‖x-(l:A)-y‖ < b := by
  change dist (proj Λ x) (proj Λ y) < b at h
  rw [dist_eq_norm,← map_sub] at h
  obtain ⟨t,ht,hs⟩ := QuotientAddGroup.exists_norm_add_lt Λ (x-y) (sub_pos.mpr h)
  refine ⟨⟨-t,Λ.neg_mem ht⟩,?_⟩
  change ‖x-(-t)-y‖ < b
  rw [show x-(-t)-y = x-y+t by abel]
  change ‖x-y+t‖ < ‖proj Λ (x-y)‖ + _ at hs
  linarith

def deck (X : Cell Λ) (c : Character Λ) : Deck Λ (A ⧸ Λ) (ZMod 2) where
  Q := quotient Λ
  onto := QuotientAddGroup.mk'_surjective Λ
  approx := approx
  m := X.m
  pos := X.pos
  systole := X.systole
  χ := binary c
  twice t := by
    simp only [binary,AddMonoidHom.coe_mk,ZeroHom.coe_mk]
    cases c.bit t <;> decide

/-- The sequence has size 1 at index 0 and size n for n positive. -/
def size (n : ℕ) := max n 1

theorem size_pos (n : ℕ) : 0 < size n := lt_of_lt_of_le Nat.zero_lt_one (le_max_right _ _)
theorem size_eq {n : ℕ} (hn : 0 < n) : size n = n := max_eq_left hn

def times (B : Type*) [AddCommGroup B] (k : ℕ) : B →+ B where
  toFun w := k • w
  map_zero' := smul_zero _
  map_add' x y := nsmul_add x y k

def family (Δ : AddSubgroup B) (n : ℕ) := Δ.map (times B (size n))

theorem mem_family {Δ : AddSubgroup B} {n : ℕ} {w : B} :
    w ∈ family Δ n ↔ ∃ u ∈ Δ, w = size n • u := by
  simp only [family,AddSubgroup.mem_map,times,AddMonoidHom.coe_mk,ZeroHom.coe_mk,eq_comm]

theorem dilates (Δ : AddSubgroup B) : Dilates (family Δ) Δ := by
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  intro w
  rw [mem_family,size_eq hn]

variable [NormedSpace ℝ A]
def scaled (φ : B →+ A) (n : ℕ) : B →+ A := ((size n:ℝ)⁻¹) • φ

theorem scaled_period (φ : B →+ A) (n : ℕ) (w : B) :
    scaled φ n (size n • w) = φ w := by
  have hp : 0 < (size n:ℝ) := by exact_mod_cast size_pos n
  rw [scaled,AddMonoidHom.smul_apply,map_nsmul,← Nat.cast_smul_eq_nsmul ℝ,inv_smul_smul₀ hp.ne']

theorem scaled_norm (φ : B →+ A) (n : ℕ) (w : B) :
    ‖scaled φ n w‖ * (size n:ℝ) = ‖φ w‖ := by
  have hp : 0 < (size n:ℝ) := by exact_mod_cast size_pos n
  rw [scaled,AddMonoidHom.smul_apply,norm_smul,norm_inv,Real.norm_natCast]
  field_simp

theorem scaled_small (φ : B →+ A) [Fintype J] (d : J → B) (δ : ℝ) (hd : 0 < δ) :
    ∀ᶠ n in atTop, ∀ i, ‖scaled φ n (d i)‖ ≤ δ := by
  apply eventually_all.mpr
  intro i
  filter_upwards [eventually_gt_atTop (0:ℕ),tendsto_natCast_atTop_atTop.eventually
    (eventually_gt_atTop (‖φ (d i)‖ / δ))] with n hn hh
  have hp : 0 < (size n:ℝ) := by exact_mod_cast size_pos n
  apply le_of_mul_le_mul_right _ hp
  rw [scaled_norm,size_eq hn,mul_comm δ]
  exact ((div_lt_iff₀ hd).mp hh).le

structure Embedding (Δ : AddSubgroup B) (Λ : AddSubgroup A) where
  φ : B →+ A
  inj : Function.Injective φ
  image : Δ.map φ = Λ

variable {Δ : AddSubgroup B} (F : Embedding Δ Λ)

omit [IsClosed (Λ : Set A)] in
theorem Embedding.free (F : Embedding Δ Λ) : Free B := by
  intro n hn x y he
  change n • x = n • y at he
  apply F.inj
  have h₁ := congrArg F.φ he
  rw [map_nsmul,map_nsmul,← Nat.cast_smul_eq_nsmul ℝ,← Nat.cast_smul_eq_nsmul ℝ] at h₁
  exact smul_right_injective A (by exact_mod_cast hn.ne' : (n:ℝ) ≠ 0) h₁

omit [IsClosed (Λ : Set A)] in
theorem Embedding.period (F : Embedding Δ Λ) {n : ℕ} {t : B} (ht : t ∈ family Δ n) :
    scaled F.φ n t ∈ Λ := by
  obtain ⟨w,hw,rfl⟩ := mem_family.mp ht
  rw [scaled_period]
  have he : F.φ w ∈ Δ.map F.φ := AddSubgroup.mem_map.mpr ⟨w,hw,rfl⟩
  rwa [F.image] at he

omit [IsClosed (Λ : Set A)] in
theorem Embedding.lift (F : Embedding Δ Λ) (n : ℕ) {t : A} (ht : t ∈ Λ) :
    ∃ w ∈ family Δ n, scaled F.φ n w = t := by
  rw [← F.image] at ht
  obtain ⟨w,hw,rfl⟩ := AddSubgroup.mem_map.mp ht
  exact ⟨_,mem_family.mpr ⟨w,hw,rfl⟩,scaled_period _ _ _⟩

def mesh (F : Embedding Δ Λ) (X : Cell Λ) (c : Character Λ) [Fintype J] (d : J → B) :
    Mesh (deck X c) (family Δ) d where
  ι := scaled F.φ
  z n u := proj Λ (scaled F.φ n (rep (family Δ n) u))
  cohere n w := by
    apply (proj_eq Λ).mpr
    rw [← map_sub]
    exact F.period ((proj_eq _).mp (proj_rep _ _))
  small := scaled_small F.φ d



def pull (F : Embedding Δ Λ) (c : Character Λ) (n : ℕ) : Character (family Δ n) where
  bit t := c.bit (scaled F.φ n t)
  sub x hx y hy := by rw [map_sub,c.sub _ (F.period hx) _ (F.period hy)]
  nonzero := by
    obtain ⟨l,hl,hi⟩ := c.nonzero
    obtain ⟨w,hw,h⟩ := F.lift n hl
    exact ⟨w,hw,by rwa [h]⟩

def next (F : Embedding Δ Λ) (c : Character Λ) : AddSubgroup B :=
  Δ ⊓ c.kernel.comap F.φ

omit [IsClosed (Λ : Set A)] in
theorem pull_kernel (F : Embedding Δ Λ) (c : Character Λ) (n : ℕ) :
    (pull F c n).kernel = family (next F c) n := by
  ext t
  change (t ∈ family Δ n ∧ c.bit (scaled F.φ n t) = false) ↔ _
  rw [mem_family,mem_family]
  constructor
  · rintro ⟨⟨w,hw,rfl⟩,he⟩
    have hu := F.period ((mem_family (n:=n) (Δ:=Δ)).mpr ⟨w,hw,rfl⟩)
    rw [scaled_period] at he hu
    exact ⟨w,⟨hw,hu,he⟩,rfl⟩
  rintro ⟨w,⟨hw,_,he⟩,rfl⟩
  exact ⟨⟨w,hw,rfl⟩,by rw [scaled_period]; exact he⟩

theorem pull_matches (F : Embedding Δ Λ) (X : Cell Λ) (c : Character Λ) (n : ℕ) :
    Matches (deck X c) (scaled F.φ n) (pull F c n) (fun l => c.bit l = true) := by
  intro t ht hb
  let l : Λ := ⟨_,F.period ht⟩
  have hu := (binary_ne c l).mpr hb
  exact ⟨l,rfl,hu,fun u h => (binary_ne c u).mp (h.trans_ne hu)⟩

variable [Fintype J] {C : Bulk B} {V : ℝ} {d : J → B}

theorem scaling [∀ n, Fintype (B ⧸ family Δ n)] (F : Embedding Δ Λ)
    (X : Cell Λ) (c : Character Λ) (hξ : ∀ x, C.ξ x = ‖F.φ x‖)
    (hv : 0 < V) (hc : ∀ᶠ n in atTop, (Fintype.card (B ⧸ family Δ n):ℝ) = V*(n:ℝ)^3) :
    Scaling (mesh F X c d) C V := by
  refine ⟨hv,hc,?_,Eventually.of_forall (fun n l => F.lift n l.2),?_⟩
  · filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    intro w
    simpa only [mesh,size_eq hn,hξ] using scaled_norm F.φ n w
  apply Eventually.of_forall
  intro n t ht hne
  apply X.systole ⟨_,F.period ht⟩
  intro he
  have hu : scaled F.φ n t = 0 := congrArg Subtype.val he
  obtain ⟨w,hw,rfl⟩ := mem_family.mp ht
  rw [scaled_period] at hu
  have hz : w = 0 := F.inj (by rw [hu,map_zero])
  exact hne (by rw [hz,smul_zero])

variable [CompactSpace (A ⧸ Λ)] [∀ n, Fintype (B ⧸ family Δ n)]
  [∀ n, DecidableEq (B ⧸ family Δ n)] {K : J → ℝ} {h : ℝ} {v : B}

theorem stage (F : Embedding Δ Λ) (X : Cell Λ) (c : Character Λ)
    (hξ : ∀ x, C.ξ x = ‖F.φ x‖)
    (hv : 0 < V) (hc : ∀ᶠ n in atTop, (Fintype.card (B ⧸ family Δ n):ℝ) = V*(n:ℝ)^3)
    (hi : LocalSpin (mesh F X c d) K h C)
    (hw : v ∈ Δ) (ho : c.bit (F.φ v) = true)
    (hmin : ∀ u ∈ Δ, c.bit (F.φ u) = true → C.ξ v ≤ C.ξ u) :
    Stage.{_,_,u,u,0} C d K h (family Δ) (family (next F c)) v := by
  refine .mk (mesh F X c d) (pull F c) (fun l => c.bit l = true) V
    (scaling F X c hξ hv hc) hi (Eventually.of_forall (pull_matches F X c)) ?_ ?_
    (Eventually.of_forall (pull_kernel F c)) ?_
  · intro t ht
    have he : (t:A) ∈ Δ.map F.φ := by rw [F.image]; exact t.2
    obtain ⟨u,hu,hu'⟩ := AddSubgroup.mem_map.mp he
    rw [← hu',← hξ]
    exact hmin u hu (by rwa [hu'])
  · filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    change n • v ∈ family Δ n ∧ c.bit (scaled F.φ n (n • v)) = true
    have he := scaled_period F.φ n v
    rw [size_eq hn] at he
    exact ⟨mem_family.mpr ⟨v,hw,by rw [size_eq hn]⟩,by rwa [he]⟩
  · rw [hξ]
    apply norm_pos_iff.mpr
    intro he
    rw [he,c.zero] at ho
    contradiction

end IsingWind.Flat

#print axioms IsingWind.Flat.binary_ne
#print axioms IsingWind.Flat.approx
#print axioms IsingWind.Flat.dilates
#print axioms IsingWind.Flat.scaled_period
#print axioms IsingWind.Flat.scaled_small
#print axioms IsingWind.Flat.Embedding.free
#print axioms IsingWind.Flat.Embedding.period
#print axioms IsingWind.Flat.Embedding.lift
#print axioms IsingWind.Flat.mesh
#print axioms IsingWind.Flat.pull_kernel
#print axioms IsingWind.Flat.pull_matches
#print axioms IsingWind.Flat.scaling
#print axioms IsingWind.Flat.stage
