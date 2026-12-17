import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.InitialPointsOverTube
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.NormSphereTopologyOfFiniteNormalization
import Desingularization.LogResolution.ResolutionOverIntegers.Complements.LogCoordinateCharts.AmbientQuasiProjectivity
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricExtension
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.UnitBall
import Desingularization.LogResolution.ResolutionOverIntegers.Complements.LogCoordinateCharts.DefiningForms
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.ProjectiveClosure
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.FiniteNormalizationOfAdicComplete
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.QuasiProjectiveOpenModel
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.InitialVariety
open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization (IsOpenInProjectiveSpaceWith pullbackAlong projectiveChart normalizedClosure PointOverResidue)
open Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction (NormClosureOpenInBoundaryBlowupModel NormSphereTopologyInduced AmbientHasQuasiProjectiveSections)
universe u

section
variable (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p]
  (red : Λ →+* κ) {e m : ℕ} (s : Fin e → Λ) (t : Fin m → Λ) (φ : Λ →+* Λ)

theorem initialModel_of_liftTopologyInduced (hFN : FiniteNormalization Λ) (hNormClosureOpen : NormClosureOpenInBoundaryBlowupModel.{u} Λ) (hNormSphereTopologyInduced : NormSphereTopologyInduced.{u} Λ) (hAQ : AmbientHasQuasiProjectiveSections.{u} Λ)
    (hQO : Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.PassesToOpenModel.{u} Λ) : ExistsInitialLevel Λ p κ red s t φ := by
  intro hB S c fd XT
  refine ⟨initialBlowupFrame hB hFN S, initialAmbientMap hB hFN S, levelZeroGenericPoint hB hFN S XT hNormClosureOpen, initialPointsOverTube S, isNhd_initialPointsOverTube hNormSphereTopologyInduced S, trdeg_eq_of_isOpenInProjectiveSpaceWith S.isOpenInProjectiveSpace,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro R hR
    have hV := mem_openSubset_of_mem_initialBlowupFrame hR
    show IsStrictNormalCrossingsPrincipal (pullback (InitialVariety.initialVariety hB hFN S).X (InitialVariety.initialVariety hB hFN S).π) R
    rw [initialVariety_space, initialVariety_boundaryIdeal, isStrictNormalCrossingsPrincipal_congr (pullback_pullback_of_isOpenSubspace hB hFN S.σY.model S.σY.op S.σY.ne hV)]
    exact S.σY.snc R hV
  · obtain ⟨J, hJ, hWJ⟩ := S.σY.model
    have hop : IsOpenSubspace S.σY.V (normalizedBlowup S.FY.X J) := hWJ ▸ S.σY.op
    exact hQO S.KY 0 S.FY J S.σY.V (InitialVariety.initialVariety hB hFN S) (hAQ S.KY S.FY S.N S.s S.isOpenInProjectiveSpace) hJ hop S.σY.ne S.σY.inv
      (initialVariety_space hB hFN S) (initialVariety_grading hB hFN S) (fun R _ => by rw [initialVariety_boundaryIdeal])
  · show (InitialVariety.initialVariety hB hFN S).p = S.F.p
    rw [initialVariety_residueChar, S.peY, S.pe]
  · intro i hi; exact absurd hi (Nat.not_lt_zero _)
  · intro R _ i; exact i.elim0
  · intro x
    exact ⟨Algebra.mem_top, x.2, rfl⟩
  · intro i; exact i.elim0
  · intro w₀ hw₀ w' hw'
    obtain ⟨-, wY₀, ⟨hRX, h1, R, hRV, hc⟩, hle, himg, hv⟩ := hw₀
    obtain ⟨-, hR', hv'⟩ := hw'
    refine ⟨wY₀, ?_, ⟨hle, ?_, ?_⟩, R, ?_, hc⟩
    · show wY₀.R ∈ (InitialVariety.initialVariety hB hFN S).X
      rw [initialVariety_space]; exact (mem_and_one_mem_pullback_of_le hB hFN S.σY.model S.σY.op hRV hRX h1 hc.1).1
    · show w'.R = (wY₀.R.comap S.e.η.val).map (XT.base.toAlgHom.comp S.e.ρ)
      rw [hR', himg, Subalgebra.map_map]
    · intro x hx
      rw [hv x hx]
      exact (hv' (S.e.ρ x)).symm
    · show R ∈ (InitialVariety.initialVariety hB hFN S).X
      rw [initialVariety_space]; exact hRV

theorem initialModel_of_finiteNormalization (hFN : FiniteNormalization Λ) (hNormClosureOpen : NormClosureOpenInBoundaryBlowupModel.{u} Λ) (hAQ : AmbientHasQuasiProjectiveSections.{u} Λ)
    (hQO : Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.PassesToOpenModel.{u} Λ) : ExistsInitialLevel Λ p κ red s t φ := by
  intro hB
  exact initialModel_of_liftTopologyInduced Λ p κ red s t φ hFN hNormClosureOpen (normSphereTopologyInduced_of_finiteNormalization hB hFN) hAQ hQO hB

theorem initialModel_of_normClosureOpenInBoundaryBlowupModel (hNormClosureOpen : NormClosureOpenInBoundaryBlowupModel.{u} Λ) : ExistsInitialLevel Λ p κ red s t φ := by
  intro hB
  have hFN : FiniteNormalization Λ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ConsOneMulXNormalization.finiteNormalization_of_frobeniusLiftBase p κ Λ red e m s t φ hB
  exact initialModel_of_finiteNormalization Λ p κ red s t φ hFN hNormClosureOpen (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.ProjectiveClosure.ambientHasQuasiProjectiveSections hB)
    (Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.passesToOpenModel_of_chartAxioms Λ (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.chartAxioms_of_frobeniusLiftBase Λ hB) (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.varietyProperties Λ hB) (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.idealSheafProperties Λ hB)
      (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.normalizedBlowupProperties Λ hB hFN)) hB

end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction
