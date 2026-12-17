import Mathlib
import Foliation.Compat.Blowups.BlowupProper
import ResolutionCharZero.Coordinates.SNCClopenRestrict
import ResolutionCharZero.Resolution.AffineCase
import ResolutionCharZero.Resolution.AffineCentersSing
import ResolutionCharZero.Resolution.AffineEmbedding
import ResolutionCharZero.Resolution.AffineExtractInputs
import ResolutionCharZero.Resolution.AffineFrozenConditions
import ResolutionCharZero.Resolution.AffineSpaceInputs
import ResolutionCharZero.Resolution.AffineTowerFacts
import ResolutionCharZero.Resolution.Extract
import ResolutionCharZero.Resolution.ExtractComponents
import ResolutionCharZero.Resolution.ExtractSingBoundary
import ResolutionCharZero.Resolution.GlobalFromAffineRelDim
import ResolutionCharZero.Resolution.KollarPrincipalization
import ResolutionCharZero.Resolution.StrongResolution
import ResolutionCharZero.Resolution.TwoEmbeddings
import Foliation.Compat.Blowups.BlowupUniversalProperty
import ResolutionCharZero.StatementExtra

universe u

open CategoryTheory AlgebraicGeometry

namespace Hironaka

theorem isStrongResolution_kollarAffineRule (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
    (p : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.IsAffine Y]
    [AlgebraicGeometry.IsReduced Y] [AlgebraicGeometry.LocallyOfFiniteType p]
    [AlgebraicGeometry.QuasiCompact p] :
    IsStrongResolution k Y p (kollarAffineRule k Y p) := by
  have hiso : ExtractionIsolates kollarPrincipalization.{u} affineEmbedsInAffineSpace
      emptyFamilyIsSNCPosition affineSpaceIsSmooth :=
    extractionIsolates_of_chartIsolation kollarPrincipalization.{u}
      chartIsolation_kollarPrincipalization
  have hSmooth : AffineFrozenSmooth kollarPrincipalization.{u} affineEmbedsInAffineSpace
      emptyFamilyIsSNCPosition affineSpaceIsSmooth :=
    affineFrozenSmooth kollarPrincipalization.{u} affineEmbedsInAffineSpace
      emptyFamilyIsSNCPosition affineSpaceIsSmooth
  have hCenters : AffineCentersOverSing kollarPrincipalization.{u} affineEmbedsInAffineSpace
      emptyFamilyIsSNCPosition affineSpaceIsSmooth extractionWorks_kollarPrincipalization :=
    affineCentersOverSing_kollarPrincipalization
  show IsStrongResolution k Y p
    (extractedAffineRule kollarPrincipalization.{u} affineEmbedsInAffineSpace
      emptyFamilyIsSNCPosition affineSpaceIsSmooth extractionWorks_kollarPrincipalization k Y p)
  exact isStrongResolution_prunedSeq kollarPrincipalization.{u} affineEmbedsInAffineSpace
    emptyFamilyIsSNCPosition affineSpaceIsSmooth extractionWorks_kollarPrincipalization
    (affineAliveEmptyAtEnd_of_isPrincAlg kollarPrincipalization.{u}
      isPrincAlg_kollarPrincipalization affineEmbedsInAffineSpace emptyFamilyIsSNCPosition
      affineSpaceIsSmooth)
    hSmooth
    (affineFrozenDense kollarPrincipalization.{u} affineEmbedsInAffineSpace
      emptyFamilyIsSNCPosition affineSpaceIsSmooth)
    hCenters
    (affineFrozenClopenInCenter kollarPrincipalization.{u} affineEmbedsInAffineSpace
      emptyFamilyIsSNCPosition affineSpaceIsSmooth)
    (affineFrozenOffBoundary kollarPrincipalization.{u} affineEmbedsInAffineSpace
      emptyFamilyIsSNCPosition affineSpaceIsSmooth)
    (affineFrozenSingEqBoundary kollarPrincipalization.{u} affineEmbedsInAffineSpace
      emptyFamilyIsSNCPosition affineSpaceIsSmooth hiso hSmooth
      extractionWorks_kollarPrincipalization hCenters)
    (affineCentersSNC kollarPrincipalization.{u} affineEmbedsInAffineSpace
      emptyFamilyIsSNCPosition affineSpaceIsSmooth)
    (affineLevelsSmooth kollarPrincipalization.{u} affineEmbedsInAffineSpace
      emptyFamilyIsSNCPosition affineSpaceIsSmooth)
    (affineBoundarySNC kollarPrincipalization.{u} affineEmbedsInAffineSpace
      emptyFamilyIsSNCPosition affineSpaceIsSmooth)
    sncRestrictsToClopen Desingularization.Blowup.blowupIsProper k Y p

theorem strongResolutionOfSingularitiesCharZeroRelDim_holds :
    StrongResolutionOfSingularitiesCharZeroRelDim.{u} :=
  strongResolutionOfSingularitiesCharZeroRelDim_of_princAlg kollarPrincipalization.{u}
    affineEmbedsInAffineSpace emptyFamilyIsSNCPosition affineSpaceIsSmooth
    isPrincAlg_kollarPrincipalization
    chartExtractionWorks_kollarPrincipalization
    extractionWorks_kollarPrincipalization
    twoEmbeddingsComparable
    isStrongResolution_kollarAffineRule

theorem weakResolutionOfSingularitiesCharZero_holds :
    WeakResolutionOfSingularitiesCharZero.{u} := by
  obtain ⟨R, hR, _, _⟩ := strongResolutionOfSingularitiesCharZeroRelDim_holds.{u}
  intro k _ _ X f _ _ _
  exact ⟨(R k X f).top, (R k X f).topMap, (hR k X f).1, (hR k X f).2.1,
    (hR k X f).2.2.1, (hR k X f).2.2.2.1⟩

end Hironaka
