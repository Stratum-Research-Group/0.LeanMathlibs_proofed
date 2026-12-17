import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionAtPrimes.ResolutionByBlowup.ResolutionByOneBlowup
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.NormalizedBlowup.Functoriality.FunctorialResolutionOfVarieties

open Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.NormalizedBlowup.SingleBlowup.ResolutionByOneBlowup

structure Variety (k : Type u) [Field k] where
  X : Scheme.{u}
  s : X ⟶ Spec (CommRingCat.of k)
  reduced : IsReduced X
  separated : IsSeparated s
  lft : LocallyOfFiniteType s
  qc : QuasiCompact s

structure IteratedBlowup (X : Scheme.{u}) where
  Y : ℕ → Scheme.{u}
  p : ∀ i, Y i ⟶ X
  π : ∀ i, Y (i + 1) ⟶ Y i
  c : ∀ i, (Y i).IdealSheafData
  p_zero : IsIso (p 0)
  π_p : ∀ i, π i ≫ p i = p (i + 1)
  blowup : ∀ i, IsBlowupAlong (π i) (c i)

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.NormalizedBlowup.Functoriality.FunctorialResolutionOfVarieties
