import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.BaseDatum
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.BoundaryIdealImageSpan
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.HomogeneousChartCoherence
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.HomogeneousImageInResidueField
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.DivisorGrading
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.DivisorConstruction
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.DefiningForms
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.GaussExtension
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.ImageInResidueFieldDomination
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.ImageInResidueField
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.ExistsNormalChartInSncLocus
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.BlowupSpaceNormalVariety
import Desingularization.LogResolution.ResolutionOverIntegers.WittVectorBase.WittVectorDVR.WittVectorDVR
import Desingularization.LogResolution.ResolutionOverIntegers.WittVectorBase.WittVectorDVR.ResidueFieldCardinality
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.NextFrameWithOrder
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.ExistsHomogeneousNormalLocalization
namespace Desingularization.LogResolution.ExistenceOfResolution.WittVectorBase.FrobeniusLiftMinors end Desingularization.LogResolution.ExistenceOfResolution.WittVectorBase.FrobeniusLiftMinors

namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.FrameOrder.UniformCokernelBound
open Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
universe u

variable (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p]
  (red : Λ →+* κ) {e m : ℕ} (s : Fin e → Λ) (t : Fin m → Λ) (φ : Λ →+* Λ)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.FrameOrder.UniformCokernelBound.divisorIsHomogeneous_of (hJ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CohenStructureAndGRings.HasOpenRegularLocusOfFiniteType Λ) (hLoc : ExistsHomogeneousNormalLocalization Λ p κ red s t φ) : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.DivisorIsHomogeneous Λ p κ red s t φ := by
  intro hM
  haveI := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.BaseDatum.HasBaseDatum.of_frobeniusLiftBase hM
  haveI := hM.isDomain
  haveI := hM.isNoetherianRing_of_frobeniusLiftBase
  haveI := hM.charZero
  intro D P G hG
  have hb := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.BaseDatum.chartAxioms Λ
  have hne : D.blowupSpace.Nonempty := ⟨P.η, P.ηmem⟩
  obtain ⟨hIdl, hch⟩ := DivisorGrading.isCoherentIdeal_pullback_and_exists_homogeneous_chart hM (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.BaseDatum.finiteNormalization_of_frobeniusLiftBase hM) D hne
  have hGP : ∀ l, G.pc l = HomogeneousDecomposition.imagePiece D.Hp.F.G P.η P.ρ l := hG
  have hc : ∀ R' ∈ P.divisorSpace, ∃ A' : Subalgebra Λ P.K', Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart A' ∧ G.IsHomogeneous A' ∧ R' ∈ Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec A' ∧
      Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec A' ⊆ P.divisorSpace ∧ ∃ S : Set P.K', S ⊆ A' ∧ (∀ f ∈ S, f ∈ G.pc 0) ∧
        ∀ R'' ∈ Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec A', P.boundaryIdeal R'' = spanIn R'' S := by
    intro R' hR'
    obtain ⟨R, hRV, hRη, hReq, -⟩ := id hR'
    obtain ⟨A, hA, hAi, hRA, hAV, S, hSA, hS0, hSg⟩ := hch R hRV
    have hAη : A ≤ P.η := le_trans (hb.spec_iff.1 hRA).2.1 hRη
    have hR'B : R' ∈ Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.imageInResidueField P.η P.ρ A) :=
      hReq ▸ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.DivisorGrading.imageInResidueField_mem_spec P hM hRA hRη
    obtain ⟨h, -, ⟨l, hl⟩, hu, hch', hsub⟩ :=
      hLoc hM hJ (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.BaseDatum.finiteNormalization_of_frobeniusLiftBase hM) D P A hA hAi hAV hAη R' hR' hR'B
    have hBi : G.IsHomogeneous (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.imageInResidueField P.η P.ρ A) :=
      Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.DivisorGrading.isHomogeneous_imageInResidueField D.Hp.F.G P.η P.ρ G hGP hAη hAi
    have hhG : h ∈ G.pc l := by rw [hG]; exact hl
    refine ⟨away (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.imageInResidueField P.η P.ρ A) h, hch', HomogeneousDecomposition.isHomogeneous_away G hBi hhG,
      HomogeneousDecomposition.mem_spec_away_of_isUnitIn hb hR'B hu, hsub, {z | ∃ y : P.η, (y : D.Hp.K) ∈ S ∧ P.ρ y = z}, ?_, ?_, ?_⟩
    · rintro z ⟨y, hy, rfl⟩
      exact Algebra.subset_adjoin (Or.inl (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.DivisorVariety.residue_mem_imageInResidueField P.η P.ρ (hSA hy)))
    · rintro z ⟨y, hy, rfl⟩
      rw [hGP]
      exact (HomogeneousDecomposition.mem_imagePiece D.Hp.F.G P.η P.ρ).2 ⟨y, hS0 _ hy, rfl⟩
    · intro R'' hR''
      have hBa : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.imageInResidueField P.η P.ρ A ≤ away (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.imageInResidueField P.η P.ρ A) h :=
        fun b hb' => Algebra.subset_adjoin (Or.inl hb')
      exact DivisorGrading.boundaryIdeal_eq_spanIn_image P hAV hAη hSA hSg hIdl (hsub hR'') (hBa.trans (hb.spec_iff.1 hR'').2.1)
  refine ⟨fun R hR => ?_, ?_, hc⟩
  · obtain ⟨A', h1, h2, h3, h4, -⟩ := hc R hR
    exact ⟨A', h1, h2, h3, h4⟩
  · apply (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.BaseDatum.idealSheafProperties Λ).inv_loc
    intro R hR
    obtain ⟨A', h1, h2, h3, -, S, hS, hS0, hSg⟩ := hc R hR
    exact ⟨A', S, h1, h2, h3, ⟨hS, hSg⟩, fun f hf => ⟨0, hS0 f hf⟩⟩

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.FrameOrder.UniformCokernelBound
