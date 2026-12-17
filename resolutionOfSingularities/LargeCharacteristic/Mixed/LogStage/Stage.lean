import LargeCharacteristic.Mixed.LogStage.Defs
import LargeCharacteristic.Stage.Basic

noncomputable section

universe u

open scoped ENNReal Classical

open AlgebraicGeometry IsLocalRing

namespace LargeCharacteristic.Mixed

section Affine

variable {R : Type*} [CommRing R] {r : ℕ}

def logVerticalFamily (st : AffineStage R r) (vert : Finset (Fin r)) (q : Ideal st.algebra)
    [q.IsPrime] : {j : Fin r // j ∈ vert ∧ st.tauElem j ∈ q} → Localization.AtPrime q :=
  fun j => algebraMap st.algebra (Localization.AtPrime q) (st.tauElem j.1)

def logV12 (p₀ d : ℕ) (st : AffineStage R r) (vert : Finset (Fin r)) : Prop :=
  ∀ (q : Ideal st.algebra) [q.IsPrime], st.IsPoint q → (∃ j ∈ vert, st.tauElem j ∈ q) →
    LogLocal p₀ d (Localization.AtPrime q) (logVerticalFamily st vert q) ∧
      ringKrullDim (Localization.AtPrime q) ≤ (d : WithBot ℕ∞)

def logS6At (st : AffineStage R r) (q : Ideal st.algebra) [q.IsPrime] : Prop :=
  IsRegularLocalRing (Localization.AtPrime q) ∧
    ∀ a : Fin r → Localization.AtPrime q,
      (∑ j ∈ Finset.univ.filter (fun j => st.tauElem j ∈ q),
          a j * algebraMap st.algebra (Localization.AtPrime q) (st.tauElem j)) ∈
        maximalIdeal (Localization.AtPrime q) ^ 2 →
      ∀ j, st.tauElem j ∈ q → a j ∈ maximalIdeal (Localization.AtPrime q)

def logV3 (st : AffineStage R r) (vert : Finset (Fin r)) : Prop :=
  ∀ (q : Ideal st.algebra) [q.IsPrime], st.IsPoint q → (∀ j ∈ vert, st.tauElem j ∉ q) →
    logS6At st q

end Affine

section Scheme

variable {X : Scheme.{u}}

def IsLogPhaseOne (p₀ d : ℕ) (st : Stage X) (vert : Finset (Fin st.r)) (U₀ : Set X)
    (Kb : X.IdealSheafData) : Prop :=
  ∀ U : X.affineOpens, (st.affine U).S1 ∧ (st.affine U).S2 ∧ (st.affine U).S3 ∧
    (st.affine U).S4 (primesIn U₀ U) ∧ (st.affine U).S5 ∧ logV12 p₀ d (st.affine U) vert ∧
    logV3 (st.affine U) vert ∧ (st.affine U).S7 (Kb.ideal U)

def IsLogPhaseTwo (st : Stage X) (U₀ : Set X) (Kb : X.IdealSheafData) : Prop :=
  ∀ U : X.affineOpens, (st.affine U).S1 ∧ (st.affine U).S2 ∧ (st.affine U).S3 ∧
    (st.affine U).S4 (primesIn U₀ U) ∧ (st.affine U).S6 ∧ (st.affine U).S7 (Kb.ideal U)

variable {p₀ d : ℕ} (LI : LogStageInvariant.{u} p₀ d)

def logPointIo (st : Stage X) (vert : Finset (Fin st.r)) (U : X.affineOpens)
    (q : Ideal (st.affine U).algebra) (hq : q.IsPrime) : Lex (ℕᵒᵈ × LogValue) :=
  haveI := hq
  LI.io (Localization.AtPrime q) (logVerticalFamily (st.affine U) vert q)

def logPointEp (st : Stage X) (vert : Finset (Fin st.r)) (U : X.affineOpens)
    (q : Ideal (st.affine U).algebra) (hq : q.IsPrime) (j : Fin st.r) : ℝ :=
  haveI := hq
  if h : j ∈ vert ∧ (st.affine U).tauElem j ∈ q then
    (LI.weights (Localization.AtPrime q) (logVerticalFamily (st.affine U) vert q) ⟨j, h⟩ : ℝ)
  else if j ∈ vert then 0
  else
    sSup {a : ℝ | 0 < a ∧ a ≤ 1 ∧
      algebraMap (st.affine U).algebra (Localization.AtPrime q) ((st.affine U).tauElem j) ∈
        LI.ideal (Localization.AtPrime q) (logVerticalFamily (st.affine U) vert q) a}

def logIoSet (st : Stage X) (vert : Finset (Fin st.r)) : Set (Lex (ℕᵒᵈ × LogValue)) :=
  {v | ∃ (U : X.affineOpens) (q : Ideal (st.affine U).algebra) (hq : q.IsPrime),
    (st.affine U).IsPoint q ∧ (∃ j ∈ vert, (st.affine U).tauElem j ∈ q) ∧
      logPointIo LI st vert U q hq = v}

def logEpSet (st : Stage X) (vert : Finset (Fin st.r)) (v : Lex (ℕᵒᵈ × LogValue)) :
    Set (Fin st.r → ℝ) :=
  {e | ∃ (U : X.affineOpens) (q : Ideal (st.affine U).algebra) (hq : q.IsPrime),
    (st.affine U).IsPoint q ∧ (∃ j ∈ vert, (st.affine U).tauElem j ∈ q) ∧
      logPointIo LI st vert U q hq = v ∧ logPointEp LI st vert U q hq = e}

def logIoMu (v : Lex (ℕᵒᵈ × LogValue)) : ℕ :=
  OrderDual.ofDual (ofLex v).1

def LogPhaseOneProgress (st' : Stage X) (vert' : Finset (Fin st'.r)) (st : Stage X)
    (vert : Finset (Fin st.r)) : Prop :=
  ∃ v v', IsLeast (logIoSet LI st vert) v ∧ IsLeast (logIoSet LI st' vert') v' ∧
    (v < v' ∨ (v = v' ∧ (logEpSet LI st' vert' v').ncard < (logEpSet LI st vert v).ncard))

end Scheme

end LargeCharacteristic.Mixed

end
