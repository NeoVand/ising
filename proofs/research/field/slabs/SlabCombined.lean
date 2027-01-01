import SlabLarge

/-! Slab estimates for the physical cubic lattice. -/
noncomputable section
namespace FieldParity.Local.Slabs
open IsingCover Finset Real Filter Topology IsingWind.Flat TilePressure
open scoped Classical
variable {κ h : ℝ}


variable {x : Cubic}

variable {I J D B : Type} [Fintype I] [LinearOrder I] [Fintype D] [Fintype B]
variable {K L b A : ℝ} {W d l k r : ℕ}

/-- The geometric part of the exceptional event estimate. It suffices to produce
the data for any finite family of legal patterns of bounded size. -/
def Coded (I J D B : Type) [Fintype I] [LinearOrder I] [Fintype D] [Fintype B]
    (F : Finset Pattern) (h L K A : ℝ) (W l k r : ℕ) :=
  ∃ (id : Pattern → J) (label : J → B) (code : J → D → ℤ),
    (∀ j ∈ F.image id, Nonempty (Record I (F.filter (fun p => id p = j)) h L K (W*r) l k r)) ∧
    Set.InjOn (fun j => (label j,code j)) (F.image id) ∧
    (∀ j ∈ F.image id, (∑ i, |(code j i:ℝ)|) ≤ 2*A*k)

theorem from_records (hk : 0 < κ) (hh : 0 < h) (hx : x ≠ 0)
    (hl : 0 ≤ L) (hK : 1 ≤ K) (hb : 0 < b) (ha : 0 < A)
    (hA : axial hk hh.le + α h/512 ≤ α h*A)
    (event : Pattern → Prop)
    (geometry : ∀ F : Finset Pattern,
      (∀ P ∈ F, P.legal x 0 ∧ event P ∧ (P.sites.card:ℝ) ≤ A*k) →
      Coded I J D B F h L K A W l k r)
    (hI : Fintype.card I ≤ 3*r) (hB : (Fintype.card B:ℝ) ≤ b^r)
    (hD : Fintype.card D ≤ d*r) (hg : (k:ℝ) ≤ 128*l*r)
    (hbig : log (base κ h K L b (α h/(512*(2*A))) W d) +
      log (2 * exp (2*axial hk hh.le)) ≤ α h*l/2) :
    let mass := fun z : Source x => if event z.val then
      exp (axial hk hh.le * k) * z.val.weight κ h else 0
    Summable mass ∧ (∑' z, mass z) ≤ 4 * exp (-(α h/512)*k) := by
  apply total hk hh hx hA k event
  intro F hf
  obtain ⟨id,label,code,hdata,hi,hs⟩ := geometry F hf
  exact exceptional hk hh hl hK hb (by positivity : 0 < 2*A)
    F id hdata label code hi hs hI hB hD hg hbig

end FieldParity.Local.Slabs
#print axioms FieldParity.Local.Slabs.from_records
