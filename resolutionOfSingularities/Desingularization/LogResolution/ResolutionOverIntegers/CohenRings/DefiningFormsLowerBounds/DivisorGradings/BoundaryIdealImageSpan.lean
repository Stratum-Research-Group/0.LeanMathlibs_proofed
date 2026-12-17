import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.BaseDatum
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.HomogeneousImageInResidueField
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.DivisorGrading
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.DefiningForms
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.NextFrameWithOrder
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.GaussExtension
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.ImageInResidueFieldDomination
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.ImageInResidueField
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.ExistsNormalChartInSncLocus
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.BlowupSpaceNormalVariety
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.ExistsHomogeneousNormalLocalization
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.HomogeneousChartCoherence
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.DivisorConstruction
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.MonomialOnTorsorResolution
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.HomogeneousDecomposition end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.HomogeneousDecomposition
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.DivisorGrading
open Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.HomogeneousDecomposition
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction
universe u

section
variable {Λ : Type u} [CommRing Λ] {p e m : ℕ} {t : Fin m → Λ} [IsDomain Λ] [IsLocalRing Λ] [IsNoetherianRing Λ] [CharZero Λ] [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.BaseDatum.HasBaseDatum Λ]
  {D : DivisorConstructionData.{u} Λ p e t} (P : DivisorPointData D)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.DivisorGrading.boundaryIdeal_eq_spanIn_image {A : Subalgebra Λ D.Hp.K} (hAV : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec A ⊆ D.blowupSpace) (hAη : A ≤ P.η) {S : Set D.Hp.K}
    (hSA : S ⊆ A) (hSg : ∀ R' ∈ Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec A, pullback D.Hp.F.X D.Hp.F.π R' = spanIn R' S)
    (hIdl : IsCoherentIdeal D.blowupSpace (pullback D.Hp.F.X D.Hp.F.π)) {R'' : Subalgebra Λ P.K'} (hX : R'' ∈ P.divisorSpace)
    (hB : imageInResidueField P.η P.ρ A ≤ R'') :
    P.boundaryIdeal R'' = spanIn R'' {z | ∃ y : P.η, (y : D.Hp.K) ∈ S ∧ P.ρ y = z} := by
  have hb := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.BaseDatum.chartAxioms Λ
  have hV := ((Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.BaseDatum.normalizedBlowupIsVariety Λ) D.Hp.K (D.j + 1) D.Hp.F D.Hp.F.X D.JJ D.Hp.F.var D.Hp.F.inv D.q.1 D.q.2.1).1
  have hvar := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.BaseDatum.varietyProperties Λ
  obtain ⟨R2, hR2V, hR2η, rfl, -⟩ := hX
  have hL2 : IsLocalSubalgebra R2 := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.VarietyProperties.isLocalSubalgebra_of_mem hb hV hR2V
  have hL'' := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.DivisorVariety.isLocalSubalgebra_imageInResidueField P.η P.ρ hR2η hL2
  obtain ⟨O, hOv, hOd⟩ := hb.val_ex hL''
  have hO'L : IsLocalSubalgebra (Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.VarietyOfWholeSpace.composite P.η P.ρ O) := Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.VarietyOfWholeSpace.isLocalSubalgebra_composite_of_isValuationSubalgebra P.η P.ρ P.ker hOv
  have hd2 := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.DivisorVariety.dominates_composite_of_dominates_imageInResidueField P.η P.ρ P.ker hR2η hL2 hOd
  have hK1 : ∀ Q : Subalgebra Λ D.Hp.K, Q ≤ P.η →
      (∀ y : P.η, (y : D.Hp.K) ∈ Q → P.ρ y ∈ imageInResidueField P.η P.ρ R2) → Q ≤ Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.VarietyOfWholeSpace.composite P.η P.ρ O := by
    intro Q hQ hQρ q hq
    exact (Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.VarietyOfWholeSpace.mem_composite P.η P.ρ).2 ⟨⟨q, hQ hq⟩, hOd.1 (hQρ _ hq), rfl⟩
  have huniq : ∀ R4 ∈ D.blowupSpace, Dominates (Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.VarietyOfWholeSpace.composite P.η P.ρ O) R4 → R4 = R2 :=
    fun R4 h4 hd4 => hvar.dom_eq hV h4 hR2V hO'L hd4 hd2
  have hAO := hK1 A hAη (fun y hy => hB (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.DivisorVariety.residue_mem_imageInResidueField P.η P.ρ hy))
  obtain ⟨R3, ⟨hR3A, hd3⟩, -⟩ := hb.centre hO'L hAO
  have hCentreEq : R3 = R2 := huniq R3 (hAV hR3A) hd3
  rw [hCentreEq] at hR3A
  have hpull2 := hSg R2 hR3A
  have hSη : S ⊆ P.η := fun s hs => hAη (hSA hs)
  unfold DivisorPointData.boundaryIdeal pullbackAlong spanIn
  apply Set.Subset.antisymm
  · refine SetLike.coe_subset_coe.2 (Submodule.span_le.2 ?_)
    rintro z ⟨x, RY, hRYV, hRYη, hx, hRYρ, rfl⟩
    have hRYO := hK1 RY hRYη hRYρ
    obtain ⟨R4, ⟨hCentreMem, hd4⟩, -⟩ := hb.centre hO'L hRYO
    obtain ⟨hR4V, hRYR4⟩ := (hvar.gen hV hRYV).1 hCentreMem
    rw [huniq R4 hR4V hd4] at hRYR4
    have hgen := (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.BaseDatum.idealSheafProperties Λ).gen hV hIdl hRYV hR2V hRYR4
    have hx2 : (x : D.Hp.K) ∈ spanIn R2 S := by
      rw [← hpull2, hgen]; exact Submodule.subset_span hx
    exact map_mem_spanIn_imageInResidueField P.η P.ρ hR2η hSη x hx2
  · refine SetLike.coe_subset_coe.2 (Submodule.span_le.2 ?_)
    rintro z ⟨y, hyS, rfl⟩
    refine Submodule.subset_span ⟨y, R2, hR2V, hR2η, ?_, fun y' hy' => Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.DivisorVariety.residue_mem_imageInResidueField P.η P.ρ hy', rfl⟩
    rw [hpull2]; exact Submodule.subset_span hyS

end
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.DivisorGrading
