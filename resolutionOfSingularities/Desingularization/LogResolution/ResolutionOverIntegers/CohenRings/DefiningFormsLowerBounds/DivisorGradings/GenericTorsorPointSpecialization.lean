import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.GenericTorsorPoint
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.DivisorConstruction
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.GaussExtension
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.DefiningForms
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.ResidueKernelLocalization
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.GenericTorsorPointExistence
import Desingularization.LogResolution.ResolutionOverIntegers.Complements.LogCoordinateCharts.LocalizationAtResidueKernel
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.TorsorPointCenter
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.VarietyProperties
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.CoherentIdeals
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricExtensionIdeals
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricExtensionDomination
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
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
universe u

variable (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p]
  (red : Λ →+* κ) {e m : ℕ} (s : Fin e → Λ) (t : Fin m → Λ) (φ : Λ →+* Λ)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.specializesGenericTorsorPoint : SpecializesGenericTorsorPoint Λ p κ red s t φ := by
  intro hW D X R' hR' h1R hdown
  haveI := hW.isNoetherianRing_of_frobeniusLiftBase; haveI := hW.isDomain
  have hB := chartAxioms_of_isNoetherianRing Λ
  have hG := gradingProperties_of_chartAxioms (k := Λ) hB
  have hV := varietyProperties_of_gradingProperties Λ hB hG
  rw [SliceResidueIsomorphism.point_eq_localizationAtResidueKernel Λ p D X]
  have hm := hR'
  rw [D.isRadiusTorsorFrame.2.2.1] at hm
  obtain ⟨A, m₁, m₂, hTorsorChart, hsp⟩ := hm
  have hu := D.isRadiusTorsorFrame.2.2.2.2.2.2.2 A m₁ m₂ hTorsorChart R' hsp
  obtain ⟨normalChart, hA0c, hRA0, -⟩ := hV.pt D.Hp.F.var hR'
  have hpt := hB.pt ⟨normalChart, hA0c, hRA0⟩
  have hloc := hpt.1
  obtain ⟨-, hBR, -⟩ := hB.spec_iff.1 hsp
  have hB0B : Algebra.adjoin Λ (((mapToExtensionField (K' := D.Hp.K) A : Subalgebra Λ D.Hp.K) : Set D.Hp.K) ∪
      {algebraMap D.H.K D.Hp.K (m₂ / m₁) * D.Tp ^ D.S.radiusExponent, (algebraMap D.H.K D.Hp.K (m₂ / m₁) * D.Tp ^ D.S.radiusExponent)⁻¹}) ≤
      radiusTorsorChart A m₁ m₂ D.S.radiusExponent D.Tp :=
    fun x hx => Algebra.subset_adjoin (show IsIntegral _ x from isIntegral_algebraMap (x := (⟨x, hx⟩ : Algebra.adjoin Λ _)))
  have hupA : mapToExtensionField (K' := D.Hp.K) A ≤ R' := fun x hx => hBR (hB0B (Algebra.subset_adjoin (Or.inl hx)))
  have hAC : A ≤ comapBase (K := D.H.K) R' := fun a ha => hupA ⟨a, ha, rfl⟩
  have hgen := hTorsorChart.2.2.2.2.2.2.2
  have hS : ∀ R ∈ spec A, pullback D.H.F.X D.H.F.π R = spanIn R {m₁} := fun R hR => by
    rw [CoherentIdeal.pullback_self_eq hB hG hV D.H.F.var D.H.F.idl (hTorsorChart.2.2.1 hR)]; exact (hgen R hR).1
  have hπR := D.isRadiusTorsorFrame.2.2.2.1 R' hR'
  rw [ExtensionFieldIdeal.pullToExtension_eq_spanIn_image hB hV D.H.F.var hTorsorChart.2.2.1 hS hloc hupA, Set.image_singleton] at hπR
  have h1' : (1 : D.Hp.K) ∈ spanIn R' {algebraMap D.H.K D.Hp.K m₁} := hπR ▸ h1R
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 h1'
  rw [Subalgebra.smul_def, smul_eq_mul] at ha
  have hm10 : m₁ ≠ 0 := fun h => by rw [h, map_zero, mul_zero] at ha; exact zero_ne_one ha
  have h1 : IsUnitIn (comapBase (K := D.H.K) R') m₁ := ⟨hAC hTorsorChart.2.2.2.1, hm10, by
    show algebraMap D.H.K D.Hp.K m₁⁻¹ ∈ R'
    rw [map_inv₀, ← eq_inv_of_mul_eq_one_left ha]; exact a.2⟩
  obtain ⟨R₀, ⟨hR₀A, hd₀⟩, -⟩ := hB.centre (CubeExtension.isLocalSubalgebra_comapBase hloc) hAC
  have h2' : (1 : D.H.K) ∈ spanIn R₀ {m₂} := by rw [← (hgen R₀ hR₀A).2]; exact one_mem R₀
  obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.1 h2'
  rw [Subalgebra.smul_def, smul_eq_mul] at hb
  have hm20 : m₂ ≠ 0 := fun h => by rw [h, mul_zero] at hb; exact zero_ne_one hb
  have h2 : IsUnitIn (comapBase (K := D.H.K) R') m₂ := ⟨hAC hTorsorChart.2.2.2.2.1, hm20, by
    rw [← eq_inv_of_mul_eq_one_left hb]; exact hd₀.1 b.2⟩
  have hr : 0 < D.S.radiusExponent := by unfold Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.EmbeddedPointData.radiusExponent; omega
  exact ResidueKernelLocalization.le_localizationAtResidueKernel D.xm.η D.Tp D.xm.ρ (D.XT.T D.j) D.isRadiusTorsorFrame.1 hB D.isRadiusTorsorFrame.2.1 (D.XT.isRadiusTorsorFrame D.j).1 D.xm.ker R' hloc
    hpt.2.1 hr hTorsorChart.1.2.1 hsp hu h1 h2 hdown

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction
