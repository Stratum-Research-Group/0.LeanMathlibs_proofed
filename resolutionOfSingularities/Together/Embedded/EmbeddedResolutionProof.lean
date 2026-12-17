import Mathlib
import Desingularization.Statements
import Desingularization.Theorems.QuasiExcellentBases
import Desingularization.Theorems.SingularLocus
import Together.Embedded.ELeaves
import Together.Embedded.StatementFive
import Together.Embedded.StatementCorollaries
import Together.Embedded.Fitting.MinorsProperty
import Together.Embedded.XSide
import Together.Embedded.XSide.Components
import Together.Embedded.XSide.Division
import Together.Embedded.XSide.Charts
import Together.Embedded.Lift
import Together.Embedded.DilatationGlobal
import Together.Embedded.ThirdBlowup
import Together.Embedded.FinalParts.Close
import Together.Embedded.EmbeddedResolution
import Together.Embedded.RegularQuotient
import Together.Embedded.SingularLocusCorollary

open AlgebraicGeometry CategoryTheory TopologicalSpace

universe u

namespace Together.Embedded.ProofOfE

open Desingularization Together.Embedded

theorem embeddedResolutionBySequenceOfMain_of (hFT : FiniteTypeQuasiExcellentTheorem.{u})
    (hG : ResidueFieldFiniteGenerationTheorem.{u}) (hFF : FFiniteFiniteGenerationTheorem.{u}) :
    EmbeddedResolutionBySequenceOfMain.{u} :=
  embeddedResolutionAssembly minorsIdealExists (XSide.xSideResolutionExists_of_parts hFT hG hFF XSide.componentsExist XSide.divisionOfFactor
    XSide.chartsOfFactor)
    liftToMExists dilatationReadyNearStrictTransform uniformDilatationBounds dilatationBlowupGood
    (secondStrictCallWithDivision_of hFT hG hFF) embeddedAssemblyOfStages blowupSequenceOfFour

theorem qef_of_perfectField (hFT : FiniteTypeQuasiExcellentTheorem.{u})
    (hG : ResidueFieldFiniteGenerationTheorem.{u}) (hFF : FFiniteFiniteGenerationTheorem.{u})
    (hPF : ∀ (K : Type u) [Field K] [PerfectField K], IsQuasiExcellentRing K)
    (k : Type u) [Field k] [PerfectField k] (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of k))
    [LocallyOfFiniteType q] [QuasiCompact q] : QEF Y := by
  have hK : ∀ (r : ℕ) [Fact r.Prime] [CharP k r], (frobenius k r).Finite :=
    fun r _ _ => RingHom.Finite.of_surjective _ (PerfectRing.bijective_frobenius (R := k) (p := r)).2
  have hFk : ∀ x : Spec (CommRingCat.of k), HasFFiniteResidueFieldAt _ x :=
    hasFFiniteResidueFieldAt_spec_field k hK
  have hFkr : HasFFiniteResidueFields k := hasFFiniteResidueFields_of_spec k hFk
  exact ⟨isNoetherian_of_lft q, isQuasiExcellent_of_lft hFT (hPF k) hFkr q,
    hasFFiniteResidueFieldAt_of_lft hG hFF q hFk⟩

theorem embeddedResolutionBySequencePerfectFieldOfGeneral_of (hFT : FiniteTypeQuasiExcellentTheorem.{u})
    (hG : ResidueFieldFiniteGenerationTheorem.{u}) (hFF : FFiniteFiniteGenerationTheorem.{u})
    (hPF : ∀ (K : Type u) [Field K] [PerfectField K], IsQuasiExcellentRing K) :
    EmbeddedResolutionBySequencePerfectFieldOfGeneral.{u} := by
  intro hE k _ _ M p _ _ hM E X Z hEsnc hZX hdense hgood
  exact hE M (qef_of_perfectField hFT hG hFF hPF k M p) hM E X Z hEsnc hZX hdense hgood

theorem embeddedResolutionOffSingularLocusOfMain_of (hFT : FiniteTypeQuasiExcellentTheorem.{u})
    (hG : ResidueFieldFiniteGenerationTheorem.{u}) (hFF : FFiniteFiniteGenerationTheorem.{u})
    (hPF : ∀ (K : Type u) [Field K] [PerfectField K], IsQuasiExcellentRing K)
    (hSC : SingularLocusClosedTheorem.{u}) :
    EmbeddedResolutionOffSingularLocusOfMain.{u} := fun hSLR hBE hBC hBP =>
  SingularLocusCorollary.embeddedResolutionOffSingularLocus_of hFT hG hFF hPF hSC
    RegularQuotient.regularQuotientIdealIsParameterPart
    (embeddedResolutionBySequenceOfMain_of hFT hG hFF hSLR hBE hBC hBP)

end Together.Embedded.ProofOfE
