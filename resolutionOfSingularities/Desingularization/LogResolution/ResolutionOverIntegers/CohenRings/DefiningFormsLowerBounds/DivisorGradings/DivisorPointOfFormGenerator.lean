import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.BaseDatum
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.EmbeddingGenericPoint
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.PointUnitsAlgebraMap
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.GeneratorLocalizationMemSpace
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.GeneratorLocalization
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.GenericTorsorPoint
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.DivisorConstruction
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.DefiningForms
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.NextFrameWithOrder
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.GaussExtension
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.ResidueMapExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction
open Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.TorsorPointExtension Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.LocalizationAtGenerator
universe u

section
variable (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p]
  (red : Λ →+* κ) {e m : ℕ} (s : Fin e → Λ) (t : Fin m → Λ) (φ : Λ →+* Λ)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.existsDivisorPoint_of_existsFormGenerator (hXi : GenericTorsorPointExists Λ p κ red s t φ) (hF : ExistsFormGeneratorAtGenericPoint Λ p κ red s t φ) (hPr : FormGeneratorIsPrime Λ p κ red s t φ) (hHom : GenericSlicePrimeHomogeneous Λ p κ red s t φ)
    (hRX : ExistsSliceResidueIso Λ p κ red s t φ) : ExistsDivisorPointData Λ p κ red s t φ := by
  intro hMB
  haveI := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.BaseDatum.HasBaseDatum.of_frobeniusLiftBase hMB; haveI := hMB.isDomain; haveI := hMB.isNoetherianRing_of_frobeniusLiftBase; haveI := hMB.charZero
  intro D
  obtain ⟨X⟩ := hXi hMB D
  obtain ⟨f, hfg, hfn⟩ := hF hMB D X
  obtain ⟨hf0, hP⟩ := hPr hMB D X f hfn hfg
  have hhom := hHom hMB D X f hfn hfg hf0 hP
  letI : IsLocalRing (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.TorsorPointExtension.localizationAtForm X f hfn.1) := NormalAffineChart.isLocalSubalgebra_iff.1 (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.TorsorPointExtension.localization_isLocal hP)
  let ρ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.TorsorPointExtension.localizationAtForm X f hfn.1 →ₐ[Λ] IsLocalRing.ResidueField (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.TorsorPointExtension.localizationAtForm X f hfn.1) :=
    IsScalarTower.toAlgHom Λ (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.TorsorPointExtension.localizationAtForm X f hfn.1) (IsLocalRing.ResidueField (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.TorsorPointExtension.localizationAtForm X f hfn.1))
  have hsurj : Function.Surjective ρ := IsLocalRing.residue_surjective
  have hker : ∀ x, ρ x = 0 ↔ ¬ IsUnitIn (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.TorsorPointExtension.localizationAtForm X f hfn.1) (x : D.Hp.K) := fun x => by
    rw [NormalAffineChart.isUnitIn_iff_isUnit, ← IsLocalRing.residue_ne_zero_iff_isUnit, not_not]; rfl
  haveI : FaithfulSMul Λ (IsLocalRing.ResidueField (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.TorsorPointExtension.localizationAtForm X f hfn.1)) := by
    rw [faithfulSMul_iff_algebraMap_injective]
    refine (injective_iff_map_eq_zero _).2 fun c hc => ?_
    by_contra hc0
    have hU : IsUnitIn (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.TorsorPointExtension.localizationAtForm X f hfn.1) (algebraMap Λ D.Hp.K c) := NormalAffineChart.IsUnitIn.mono (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.TorsorPointExtension.point_le_localization X hfn.1) (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.TorsorPointExtension.isUnitIn_algebraMap_of_ne_zero X c hc0)
    have h2 : ρ (algebraMap Λ (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.TorsorPointExtension.localizationAtForm X f hfn.1) c) = 0 := by rw [AlgHom.commutes]; exact hc
    exact (hker _).1 h2 hU
  obtain ⟨ρX, hXs, hXk, hXa, hXT⟩ := hRX hMB D X f hfn hfg hf0 hP _ ρ hsurj hker
  obtain ⟨ηY, hYm, hYle, ρY, hYeq, hYker, heY⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.TorsorPointExtension.exists_point_space_residueMap_extension ρ hker
  have hξη := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.TorsorPointExtension.point_le_localization X hfn.1
  have himg : ∀ (z : D.Hp.K) (hz : z ∈ X.ξ), ρ ⟨z, hξη hz⟩ ∈ imageInResidueField (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.TorsorPointExtension.localizationAtForm X f hfn.1) ρ X.ξ :=
    fun z hz => ⟨⟨z, hξη hz⟩, hz, rfl⟩
  refine ⟨{
      ξ := X.ξ, ξmem := X.ξmem, ξoff := X.ξoff, ξover := X.ξover, ξT := X.ξT, ξgen := X.ξgen,
      f := f, fgen := hfg, fne := hf0, fnu := hfn, η := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.TorsorPointExtension.localizationAtForm X f hfn.1, ηmem := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.TorsorPointExtension.localization_mem_of_isNoetherianRing hP, ξη := hξη,
      ηmax := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.TorsorPointExtension.nonUnits_localization_eq_spanIn hP, ηloc := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.TorsorPointExtension.exists_eq_div_of_mem_localization hP, ηhom := hhom, K' := IsLocalRing.ResidueField (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.TorsorPointExtension.localizationAtForm X f hfn.1),
      ρ := ρ, surj := hsurj, ker := hker, Tξ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.TorsorPointExtension.coordinate_mem_point X, ηY := ηY, ηYmem := hYm, ηYle := hYle, ρY := ρY,
      ρYeq := hYeq, ρYker := hYker, ρX := ρX, ρXsurj := hXs, ρXker := hXk, agreeX := ?_, agreeT := ?_ }⟩
  · intro x
    obtain ⟨h1, hρY⟩ := hYeq ⟨x, heY x.2⟩
    obtain ⟨hx', hy', hag⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.TorsorPointExtension.exists_residueMap_comp_eq x
    have hy2 := himg _ (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.TorsorPointExtension.algebraMap_mem_point X hy')
    refine ⟨heY x.2, by rw [hρY]; exact hy2, ?_⟩
    have hs : (⟨ρY ⟨x, heY x.2⟩, by rw [hρY]; exact hy2⟩ : imageInResidueField (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.TorsorPointExtension.localizationAtForm X f hfn.1) ρ X.ξ) = ⟨_, hy2⟩ :=
      Subtype.ext hρY
    rw [hs, hXa ⟨_, hy'⟩ ⟨_, hξη (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.TorsorPointExtension.algebraMap_mem_point X hy')⟩ rfl hy2, hag]
    rfl
  · intro i
    refine ⟨himg _ (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.TorsorPointExtension.coordinate_mem_point X i), ?_⟩
    induction i using Fin.lastCases with
    | last =>
      rw [hXT ⟨D.torusCoordinates (Fin.last D.j), hξη (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.TorsorPointExtension.coordinate_mem_point X _)⟩ (by simp [DivisorConstructionData.torusCoordinates])]
      simp [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.BlowupTorsorTower.torusCoordinates]
    | cast i =>
      obtain ⟨hT, hTeq⟩ := D.levelHypotheses.2.2.2.2.2.2.2.2.1 i
      rw [hXa ⟨_, hT⟩ ⟨D.torusCoordinates i.castSucc, hξη (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.TorsorPointExtension.coordinate_mem_point X _)⟩ (by simp [DivisorConstructionData.torusCoordinates]), hTeq]
      simp [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.BlowupTorsorTower.torusCoordinates]

end
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction
