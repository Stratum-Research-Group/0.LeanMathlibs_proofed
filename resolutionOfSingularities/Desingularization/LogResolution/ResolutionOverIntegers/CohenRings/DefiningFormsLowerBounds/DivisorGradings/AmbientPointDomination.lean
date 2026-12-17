import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.BaseDatum
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.AmbientPointGeneration
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.ResidueTorsorCoordinates
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.DivisorPointDomination
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.ImageInResidueFieldPreimage
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.DivisorPointCoordinates
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.DivisorConstruction
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.DefiningForms
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.NextFrameWithOrder
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.GaussExtension
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.DivisorBirationalOntoImage
import Desingularization.LogResolution.ResolutionOverIntegers.Complements.LogCoordinateCharts.ComapBaseLocalSubalgebra
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.DominatingLocalSubalgebra end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.DominatingLocalSubalgebra
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.ResidueToTorsorField
open Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.DominatingLocalSubalgebra
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
universe u

variable {Λ : Type u} [CommRing Λ] {p e m : ℕ} {t : Fin m → Λ}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.ResidueToTorsorField.exists_ambientPoint_dominated_of_mem_divisorSpace (hB : ChartAxioms Λ) (hV : VarietyProperties Λ) {D : DivisorConstructionData Λ p e t} (P : DivisorPointData D) {R : Subalgebra Λ P.K'} (hR : R ∈ P.divisorSpace) :
    ∃ RY ∈ D.S.FY.X, ∃ _ : RY ≤ P.ηY, ∀ x : P.ηY, (x : D.S.KY) ∈ RY →
      P.ρY x ∈ R ∧ (¬ IsUnitIn RY (x : D.S.KY) → ¬ IsUnitIn R (P.ρY x)) := by
  obtain ⟨R₀, h0, hle, rfl, _⟩ := hR
  have hR0loc := isLocalSubalgebra_of_mem_normalizedBlowup hB h0
  obtain ⟨Rp, hp, _, _, _, _, _, _, hd0⟩ := (h0 : R₀ ∈ normalizedBlowup D.Hp.F.X D.JJ)
  have hp' : Rp ∈ radiusTorsorOfIdeals D.H.F.G D.H.F.X D.H.F.π unitIdeal D.S.radiusExponent D.Tp := by
    rw [← D.isRadiusTorsorFrame.2.2.1]; exact hp
  obtain ⟨A, m₁, m₂, hRadiusTorsorChartData, hspA⟩ := hp'
  have hRploc : IsLocalSubalgebra Rp := (hB.spec_iff.1 hspA).1
  have hAle : A ≤ comapBase (K := D.H.K) Rp := fun a ha =>
    le_of_mem_spec_of_chartAxioms hB hspA (le_normalization _ (Algebra.subset_adjoin (Or.inl ⟨a, ha, rfl⟩)))
  obtain ⟨RH, ⟨hRHA, hdH⟩, _⟩ := hB.centre (isLocalSubalgebra_comapBase hRploc) hAle
  have hRH : RH ∈ D.H.F.X := hRadiusTorsorChartData.2.2.1 hRHA
  have hnon : ∀ c ∈ nonUnitsIn RH, ¬ IsUnitIn R₀ (algebraMap D.H.K D.Hp.K c) := by
    intro c hc hu
    have h1 := hdH.2 hc
    have h2 : algebraMap D.H.K D.Hp.K c ∈ nonUnitsIn Rp := ⟨h1.1, fun hu' => h1.2 (isUnitIn_comapBase hu')⟩
    exact (hd0.2 h2).2 hu
  obtain ⟨RY, hRYm, hRYle, hdY⟩ := D.ym.dom RH hRH
  have hx : ∀ x : D.ym.η, (x : D.S.KY) ∈ RY → algebraMap D.H.K D.Hp.K (D.ym.ρ x) ∈ R₀ :=
    fun x hx => hd0.1 (hdH.1 (hdY x hx).1)
  have hRY := le_basePoint_of_map_mem_divisorPoint hB hV P hRYm hRYle (fun x hx' => hle (hx x hx'))
  refine ⟨RY, hRYm, hRY, fun x hxRY => ?_⟩
  obtain ⟨h, hρ⟩ := P.ρYeq x
  have hmem := hx ⟨x, P.ηYle x.2⟩ hxRY
  refine ⟨?_, fun hn => ?_⟩
  · rw [hρ]; exact mem_imageInResidueField.2 ⟨_, hmem, rfl⟩
  · have h1 := (hdY ⟨x, P.ηYle x.2⟩ hxRY).2 hn
    have h2 := hnon _ ⟨(hdY ⟨x, P.ηYle x.2⟩ hxRY).1, h1⟩
    rw [hρ]; exact not_isUnitIn_imageInResidueField P.ker hR0loc hle hmem h2

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.ResidueToTorsorField
