import LargeCharacteristic.Excellent.Defs
import LargeCharacteristic.Stage.Points

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory
open scoped ENNReal

namespace LargeCharacteristic.Excellent

variable {k : Type u} [Field k] {X : Scheme.{u}}

namespace Stage

variable {d : ℕ} (I : ExcStageInvariant k d) (f : X ⟶ Spec (CommRingCat.of k)) (st : Stage X)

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
    (st.affine U).IsPoint q ∧ pointIo I f st U q hq = v}

def epSet (v : Lex (ℕᵒᵈ × ℝ≥0∞)) : Set (Fin st.r → ℝ) :=
  {e | ∃ (U : X.affineOpens) (q : Ideal (st.affine U).algebra) (hq : q.IsPrime),
    (st.affine U).IsPoint q ∧ pointIo I f st U q hq = v ∧ pointEp I f st U q hq = e}

end Stage

variable {d : ℕ}

def PhaseOneProgress (I : ExcStageInvariant k d) (f : X ⟶ Spec (CommRingCat.of k))
    (st' st : Stage X) : Prop :=
  ∃ v v', IsLeast (Stage.ioSet I f st) v ∧ IsLeast (Stage.ioSet I f st') v' ∧
    (v < v' ∨ (v = v' ∧ (Stage.epSet I f st' v').ncard < (Stage.epSet I f st v).ncard))

end LargeCharacteristic.Excellent

end
