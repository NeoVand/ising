import GlueNetwork
/-! A finite induced subgraph, its exterior and the crossing bonds.
The edge and site equivalences contain geometric data only. -/
noncomputable section
namespace FieldGlue
open Finset IsingCover FieldParity
open scoped Classical
variable {V E W A : Type} {G : Graph V E} {N : Net W A}

structure Split (G : Graph V E) (N : Net W A) where
  U : Type
  B : Type
  C : Type
  finiteU : Fintype U
  finiteB : Fintype B
  finiteC : Fintype C
  H : Graph U B
  vertices : W ⊕ U ≃ V
  edges : A ⊕ (B ⊕ C) ≃ E
  srcA : ∀ i, G.src (edges (.inl i)) = vertices (.inl (N.src i))
  dstA : ∀ i, G.dst (edges (.inl i)) = vertices (.inl (N.dst i))
  srcB : ∀ i, G.src (edges (.inr (.inl i))) = vertices (.inr (H.src i))
  dstB : ∀ i, G.dst (edges (.inr (.inl i))) = vertices (.inr (H.dst i))
  cross : ∀ i, let e := edges (.inr (.inr i))
               ∃ w u, (G.src e = vertices (.inl w) ∧ G.dst e = vertices (.inr u)) ∨
                      (G.dst e = vertices (.inl w) ∧ G.src e = vertices (.inr u))
  KA : ∀ i, G.K (edges (.inl i)) = N.K i
  KB : ∀ i, G.K (edges (.inr (.inl i))) = H.K i
  hB : ∀ u, G.h (vertices (.inr u)) = H.h u

attribute [instance] Split.finiteU Split.finiteB Split.finiteC
namespace Split
variable (S : Split G N)

def inside (w : W) := S.vertices (.inl w)
def outside (u : S.U) := S.vertices (.inr u)
def emb (e : A) := S.edges (.inl e)
def ext (e : S.B) := S.edges (.inr (.inl e))
def crossEdge (e : S.C) := S.edges (.inr (.inr e))

def mix (a : Charge A) (b : Config S.U S.B) : Config V E :=
  Sum.elim
    (fun v => Sum.elim (fun _ => none) (fun u => b (.inl u)) (S.vertices.symm v))
    (fun e => Sum.elim a (Sum.elim (fun j => b (.inr j)) (fun _ => none)) (S.edges.symm e))

variable (a : Charge A) (b : Config S.U S.B)

@[simp] theorem at_in (w : W) : S.mix a b (.inl (S.inside w)) = none := by
  simp [mix,inside]

@[simp] theorem at_out (u : S.U) : S.mix a b (.inl (S.outside u)) = b (.inl u) := by
  simp [mix,outside]

@[simp] theorem at_A (e : A) : S.mix a b (.inr (S.emb e)) = a e := by
  simp [mix,emb]

@[simp] theorem at_B (e : S.B) : S.mix a b (.inr (S.ext e)) = b (.inr e) := by
  simp [mix,ext]

@[simp] theorem at_C (e : S.C) : S.mix a b (.inr (S.crossEdge e)) = none := by
  simp [mix,crossEdge]

theorem inject {a a' : Charge A} {b b' : Config S.U S.B}
    (h : S.mix a b = S.mix a' b') : a = a' ∧ b = b' := by
  constructor
  · funext e
    exact by simpa using congrFun h (.inr (S.emb e))
  · funext i
    cases i with
    | inl u => simpa using congrFun h (.inl (S.outside u))
    | inr e => simpa using congrFun h (.inr (S.ext e))

def paste (x : W → Bool) (y : S.U → Bool) (v : V) :=
  Sum.elim x y (S.vertices.symm v)

@[simp] theorem paste_in (x : W → Bool) (y : S.U → Bool) :
    S.paste x y ∘ S.inside = x := by funext w; simp [paste,inside]

@[simp] theorem paste_out (x : W → Bool) (y : S.U → Bool) :
    S.paste x y ∘ S.outside = y := by funext w; simp [paste,outside]

def labels : (W → Bool) × (S.U → Bool) ≃ (V → Bool) where
  toFun z := S.paste z.1 z.2
  invFun t := (t ∘ S.inside,t ∘ S.outside)
  left_inv z := by simp
  right_inv t := by
    funext v
    obtain ⟨i,rfl⟩ := S.vertices.surjective v
    cases i <;> simp [paste,inside,outside]

end Split
end FieldGlue
#print axioms FieldGlue.Split.at_in
#print axioms FieldGlue.Split.at_out
#print axioms FieldGlue.Split.at_A
#print axioms FieldGlue.Split.at_B
#print axioms FieldGlue.Split.at_C
#print axioms FieldGlue.Split.inject
#print axioms FieldGlue.Split.paste_in
#print axioms FieldGlue.Split.paste_out

