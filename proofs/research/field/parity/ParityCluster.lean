import ParityIsing

noncomputable section
namespace FieldParity
open IsingCover IsingCover.Graph
open scoped Classical
variable {V E : Type*} (G : Graph V E) (a : Config V E)

def occupied (a : Config V E) (e : E) := decide (a (.inr e) ≠ none)
def rep (v : V) := G.root (untwisted E) (occupied a) v
def Free (r : V) := ∀ v, rep G a v = r → a (.inl v) = none

theorem edge_rep {e : E} (h : a (.inr e) ≠ none) :
    rep G a (G.src e) = rep G a (G.dst e) :=
  (Walk.edge (G:=G) (f:=untwisted E) (ω:=occupied a) e (by simp [occupied,h])).same_root

theorem rep_eq (u v : V) :
    rep G a u = rep G a v ↔ ∃ b, G.Walk (untwisted E) (occupied a) u v b := by
  constructor
  · intro h
    obtain ⟨b,hu⟩ := G.root_path (untwisted E) (occupied a) u
    obtain ⟨d,hv⟩ := G.root_path (untwisted E) (occupied a) v
    unfold rep at h
    rw [h] at hu
    exact ⟨_,hu.rev.join hv⟩
  · rintro ⟨_,w⟩
    exact w.same_root

theorem constant_label {t : Spin V} (ht : Valid G a t) (v : V) :
    t (rep G a v) = t v := by
  obtain ⟨_,p⟩ := G.root_path (untwisted E) (occupied a) v
  suffices ∀ u w b, G.Walk (untwisted E) (occupied a) u w b → t u = t w from
    this _ _ _ p
  intro u w b q
  induction q with
  | nil => rfl
  | edge e he => exact ht (.inr e) (by simpa [occupied] using he)
  | join _ _ h k => exact h.trans k
  | rev _ h => exact h.symm

theorem free_label {t : Spin V} (ht : Valid G a t) {r : V} (hr : t r = true) :
    Free G a r := by
  intro v hv
  by_contra h
  have he : t v = false := ht (.inl v) h
  have hh := constant_label G a ht v
  rw [hv,hr,he] at hh
  contradiction

variable [DecidableEq V]
def mark (r : V) (v : V) := decide (rep G a v = r)

theorem valid_mark {r : V} (h : Free G a r) : Valid G a (mark G a r) := by
  rintro (v|e) he
  · change decide (rep G a v = r) = false
    exact decide_eq_false (fun hv => he (h v hv))
  · change mark G a r (G.src e) = mark G a r (G.dst e)
    simp [mark,edge_rep G a he]

variable [Fintype V] [Fintype E]

theorem decompose (f : Mask E) (t : Spin V) :
    flux G a f t = ∏ r : V, flux G a f (fun v => t v && mark G a r v) := by
  unfold flux
  rw [Finset.prod_comm]
  apply Finset.prod_congr rfl
  intro i _
  rw [Finset.prod_eq_single (rep G a (Sum.elim id G.src i))]
  · cases i <;> simp [mark,left]
  · intro r _ h
    cases i <;> simp only [Sum.elim_inl,Sum.elim_inr,id_eq] at h <;> simp [mark,left,Ne.symm h,phase,ε]
  · simp

theorem odd_component (f : Mask E) :
    OddFlux G a f ↔ ∃ r, Free G a r ∧ flux G a f (mark G a r) ≠ 1 := by
  constructor
  · rintro ⟨t,ht,h⟩
    rw [decompose] at h
    by_contra! hn
    apply h
    apply Finset.prod_eq_one
    intro r _
    have hh : (fun v => t v && mark G a r v) =
        if t r then mark G a r else fun _ => false := by
      ext v
      by_cases he : rep G a v = r
      · have hc := constant_label G a ht v
        rw [he] at hc
        cases hr : t r <;> simp [mark,he,← hc,hr]
      · cases hr : t r <;> simp [mark,he]
    rw [hh]
    split_ifs with hr
    · exact hn _ (free_label G a ht hr)
    · apply Finset.prod_eq_one
      intro i _
      cases i <;> simp [phase,ε,left]
  · rintro ⟨r,hr,h⟩
    exact ⟨_,valid_mark G a hr,h⟩


omit [Fintype V] [Fintype E] in
theorem at_site (v : V) : Witness G a {v} ↔ Free G a (rep G a v) := by
  constructor
  · rintro ⟨t,ht,h⟩
    apply free_label G a ht
    rw [constant_label G a ht]
    cases hv : t v <;> simp_all [source,ε]
  · intro h
    exact ⟨_,valid_mark G a h,by norm_num [source,mark,ε]⟩

omit [DecidableEq V] in
theorem valid_even {t : Spin V} (ht : Valid G a t) : boundary G a t = 1 := by
  apply Finset.prod_eq_one
  intro i _
  by_cases he : a i = none
  · simp [phase,he]
  · simp [ht i he,phase,ε]

theorem pair_connected (u v : V) (hp : Parity G a (signs {u} {v}))
    (hv : Free G a (rep G a v)) : rep G a u = rep G a v := by
  have he := hp (mark G a (rep G a v))
  rw [valid_even G a (valid_mark G a hv)] at he
  by_contra hn
  norm_num [signs, source,mark,hn,ε] at he

variable [DecidableEq E]

theorem odd_deficit (f : Mask E) :
    1 - G.coverZ f / G.Z^2 =
    (∑ b, if Empty G b ∧ (∃ r, Free G b r ∧ flux G b f (mark G b r) ≠ 1)
          then mass G b else 0) / G.Z^2 := by
  rw [deficit]
  simp only [odd_component]

theorem spin_pair (u v : V) :
    spinJoint G {u} {v} / G.Z - (spinSum G {u} / G.Z) * (spinSum G {v} / G.Z) =
    (∑ b, if Parity G b (signs {u} {v}) ∧ Free G b (rep G b v) ∧ rep G b u = rep G b v
          then mass G b else 0) / G.Z^2 := by
  rw [covariance]
  congr 1
  apply Finset.sum_congr rfl
  intro b _
  simp only [at_site]
  by_cases hp : Parity G b (signs {u} {v})
  · by_cases hv : Free G b (rep G b v)
    · simp [hp,hv,pair_connected G b u v hp hv]
    · simp [hv]
  · simp [hp]
end FieldParity
#print axioms FieldParity.rep_eq
#print axioms FieldParity.odd_component
#print axioms FieldParity.at_site
#print axioms FieldParity.pair_connected
#print axioms FieldParity.odd_deficit
#print axioms FieldParity.spin_pair
