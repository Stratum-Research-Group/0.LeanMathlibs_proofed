import LargeCharacteristic.Stage.Invariant

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory
open scoped ENNReal

namespace LargeCharacteristic

variable {k : Type u} [Field k] {X : Scheme.{u}}

def baseRingHom (f : X ⟶ Spec (CommRingCat.of k)) (U : X.affineOpens) : k →+* Γ(X, U) :=
  (X.presheaf.map (homOfLE (le_top : U.1 ≤ ⊤)).op).hom.comp
    (f.appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom)

def ioMu (v : Lex (ℕᵒᵈ × ℝ≥0∞)) : ℕ :=
  OrderDual.ofDual (ofLex v).1

namespace Stage

variable {d : ℕ} (I : StageInvariant k d) (f : X ⟶ Spec (CommRingCat.of k)) (st : Stage X)

def pointIo (U : X.affineOpens) (q : Ideal (st.affine U).algebra) (hq : q.IsPrime) :
    Lex (ℕᵒᵈ × ℝ≥0∞) :=
  letI : Algebra k Γ(X, U) := (baseRingHom f U).toAlgebra
  haveI := hq
  I.io (Localization.AtPrime q)

def pointEp (U : X.affineOpens) (q : Ideal (st.affine U).algebra) (hq : q.IsPrime) (j : Fin st.r) :
    ℝ :=
  letI : Algebra k Γ(X, U) := (baseRingHom f U).toAlgebra
  haveI := hq
  sSup {a : ℝ | 0 < a ∧ a ≤ 1 ∧
    algebraMap (st.affine U).algebra (Localization.AtPrime q) ((st.affine U).tauElem j) ∈
      I.ideal (Localization.AtPrime q) a}

def ioSet : Set (Lex (ℕᵒᵈ × ℝ≥0∞)) :=
  {v | ∃ (U : X.affineOpens) (q : Ideal (st.affine U).algebra) (hq : q.IsPrime),
    (st.affine U).IsPoint q ∧ st.pointIo I f U q hq = v}

def epSet (v : Lex (ℕᵒᵈ × ℝ≥0∞)) : Set (Fin st.r → ℝ) :=
  {e | ∃ (U : X.affineOpens) (q : Ideal (st.affine U).algebra) (hq : q.IsPrime),
    (st.affine U).IsPoint q ∧ st.pointIo I f U q hq = v ∧ st.pointEp I f U q hq = e}

def indexSet : Set ℕ :=
  {n | ∃ (U : X.affineOpens) (q : Ideal (st.affine U).algebra),
    (st.affine U).IsPoint q ∧ (degreeGroup q).index = n}

def groupsOfIndex (n : ℕ) : Set (AddSubgroup (Fin st.r → ℤ)) :=
  {M | ∃ (U : X.affineOpens) (q : Ideal (st.affine U).algebra),
    (st.affine U).IsPoint q ∧ degreeGroup q = M ∧ M.index = n}

end Stage

variable {d : ℕ}

def PhaseOneProgress (I : StageInvariant k d) (f : X ⟶ Spec (CommRingCat.of k))
    (st' st : Stage X) : Prop :=
  ∃ v v', IsLeast (st.ioSet I f) v ∧ IsLeast (st'.ioSet I f) v' ∧
    (v < v' ∨ (v = v' ∧ (st'.epSet I f v').ncard < (st.epSet I f v).ncard))

def PhaseTwoProgress (st' st : Stage X) : Prop :=
  ∃ m m', IsGreatest st.indexSet m ∧ IsGreatest st'.indexSet m' ∧
    (m' < m ∨ (m' = m ∧ (st'.groupsOfIndex m').ncard < (st.groupsOfIndex m).ncard))

end LargeCharacteristic

end
