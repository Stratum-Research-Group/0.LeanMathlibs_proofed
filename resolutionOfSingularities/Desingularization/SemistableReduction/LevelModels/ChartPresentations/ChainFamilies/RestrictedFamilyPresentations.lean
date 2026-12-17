import Desingularization.SemistableReduction.SeriesFamilies.RestrictFamilyLifts
import Desingularization.SemistableReduction.LevelModels.ChartPresentations.ChainFamilies.ResidueImage
import Desingularization.SemistableReduction.LevelModels.ChartPresentations.ChainFamilies.RestrictedPresentation
import Desingularization.SemistableReduction.LevelModels.ChartPresentations.ChainFamilies.RestrictedFrames
import Desingularization.SemistableReduction.LevelModels.ChartPresentations.ChainFamilies.StableChains
import Desingularization.SemistableReduction.LevelModels.ChartPresentations.PresentationChains.ChartFamily
import Desingularization.SemistableReduction.LevelModels.ChartPresentations.PresentationChains.ChainLifting
import Desingularization.SemistableReduction.LevelModels.ChartPresentations.PresentationChains.StrictlyStableIdealExtension
import Desingularization.SemistableReduction.LevelModels.ChartPresentations.GluedCharts.Restriction
import Desingularization.SemistableReduction.Patching.SncChartsAndGluing
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.GlobalPresentations.LogBlowupsAndTaylorIdeals
import Desingularization.SemistableReduction.LevelModels.ChartPresentations.CentersOnNormalizedBlowups.SemistableReductionHypotheses
import Desingularization.SemistableReduction.LevelModels.ChartPresentations.UniformizerFrames.LocalizedFrameCompatibility
import Desingularization.SemistableReduction.LevelModels.ChartPresentations.UniformizerFrames.UniformizerFrame
import Desingularization.SemistableReduction.LocalDominatingModels.LocalDominatingModels
import Desingularization.SemistableReduction.LocalDominatingModels.LocalizedFrames
import Desingularization.CubePatching.PointwiseToGerm
import Desingularization.SemistableReduction.ProjectiveResolution.ProjectiveResolutionPrimeChar
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.BlowupFamilies.ChainFamilyStability.RestrictedFamily
open Desingularization.SemistableReduction Desingularization
open Desingularization.SemistableReduction.BallFamilies
open Desingularization.SemistableReduction.BallFamilies.RestrictedFamilies
open Desingularization.SemistableReduction.BallPresentations hiding PresentationChain PresentationChain.CodimLE PresentationChain.IsGaussPoint PresentationChain.IsStable PresentationChain.IsPresentationWordAt ChainLiftsToBlowup CodimLEBlowupAndUnitIdeal PresentationFamily PresentationFamily.presentationsAt
open Desingularization.SemistableReduction.BlowupFamilies.PresentationChain
open Desingularization.SemistableReduction.BirationalAlgebra
open Desingularization.SemistableReduction.SingularLocusIdeals
open Desingularization.SemistableReduction.BlowupFamilies.StableClosureSnc
open Desingularization.SemistableReduction.BlowupFamilies.ChainFamilyStability
universe u
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']
variable {X : Desingularization.LogRegularModels.Model k K} {ξ : Subalgebra k K} {ρ : ξ →ₐ[k] K'}

lemma exists_eq_restrictPres_of_mem_presAt_restrictFamily (hB : SubalgebraSpectrumProperties k) (hK : CoeffPreservationProperties k) (hAlg : CarrierBaseChange k) (hI : ResidueMapInducedPresentationProperties k) (hRB : NormalizedClosureProperties k) (hV : NormalVarietyProperties k)
    (hX : Desingularization.LogRegularModels.IsNormalVariety X) (hξ : ξ ∈ X) (hρ : IsResidueMap ξ ρ) (m : ChartFamily X)
    (hex : ∀ i : {i : m.ι // m.A i ≤ ξ}, ∃ p', Induces ξ ρ (m.p i.1) p')
    (hvt : ∀ R ∈ X, R ≤ ξ → R ∈ m.vt) (V' : Desingularization.LogRegularModels.Model k K') (hV' : V' = restrictSpace X ρ)
    {R' : Subalgebra k K'} (hR' : R' ∈ restrictSpace X ρ) {R : Subalgebra k K} (hBel : LiesOverPoint X ρ R' R) {p' : LocalPresentation k K'}
    (hp' : p' ∈ (restrictedFamily hB hK hAlg hI hRB hX hξ hρ m hex hvt V' hV').presentationsAt R') :
    ∃ i : {i : m.ι // m.A i ≤ ξ}, p' = restrictedPresentation m hex i ∧ R ∈ Desingularization.LogRegularModels.spec (m.A i.1) ∧
      R' ∈ Desingularization.LogRegularModels.spec (Desingularization.LogRegularModels.normalization (residueImage ρ (m.A i.1))) := by
  obtain ⟨hvar, huniq, -, h4, -⟩ := hRB X ξ ρ hX hξ hρ
  obtain ⟨i, rfl, R₀', hR₀', hd⟩ := hp'
  have hc := h4 (m.A i.1) (m.chart i.1).1 (m.chart i.1).2.1 i.2
  obtain ⟨-, R1, hR1, hB1⟩ := (hc.2.2.1 R₀').1 hR₀'
  have hloc : IsLocalSubalgebra R' := isLocalSubalgebra_of_mem hB hV hvar hR'
  have hB1' : LiesOverPoint X ρ R' R1 := ⟨hB1.1, hB1.2.1, dominates_trans hd hB1.2.2⟩
  obtain rfl := huniq R' R1 R hloc hB1' hBel
  exact ⟨i, rfl, hR1, (hc.2.2.1 R').2 ⟨hR', R1, hR1, hBel⟩⟩

lemma exists_mem_presAt_restrictFamily_induces (hB : SubalgebraSpectrumProperties k) (hK : CoeffPreservationProperties k) (hAlg : CarrierBaseChange k) (hI : ResidueMapInducedPresentationProperties k) (hRB : NormalizedClosureProperties k) (hV : NormalVarietyProperties k)
    (hX : Desingularization.LogRegularModels.IsNormalVariety X) (hξ : ξ ∈ X) (hρ : IsResidueMap ξ ρ) (m : ChartFamily X)
    (hex : ∀ i : {i : m.ι // m.A i ≤ ξ}, ∃ p', Induces ξ ρ (m.p i.1) p')
    (hvt : ∀ R ∈ X, R ≤ ξ → R ∈ m.vt) (V' : Desingularization.LogRegularModels.Model k K') (hV' : V' = restrictSpace X ρ)
    {R' : Subalgebra k K'} (hR' : R' ∈ restrictSpace X ρ) {R : Subalgebra k K} (hBel : LiesOverPoint X ρ R' R) {p : LocalPresentation k K}
    (hp : p ∈ m.presAt R) :
    ∃ p' ∈ (restrictedFamily hB hK hAlg hI hRB hX hξ hρ m hex hvt V' hV').presentationsAt R', Induces ξ ρ p p' := by
  obtain ⟨i, rfl, hRi⟩ := exists_eq_pres_mem_spec_of_mem_presAt hB hV hX m hBel.1 hp
  have hle : m.A i ≤ ξ := (le_of_mem_spec hB hRi).trans hBel.2.1
  obtain ⟨-, -, -, h4, -⟩ := hRB X ξ ρ hX hξ hρ
  have hc := h4 (m.A i) (m.chart i).1 (m.chart i).2.1 hle
  exact ⟨restrictedPresentation m hex ⟨i, hle⟩, ⟨⟨i, hle⟩, rfl, R', (hc.2.2.1 R').2 ⟨hR', R, hRi, hBel⟩, dominates_refl R'⟩,
    induces_restrictPres m hex ⟨i, hle⟩⟩

lemma restrictFamily_presAt_correspond (hB : SubalgebraSpectrumProperties k) (hK : CoeffPreservationProperties k) (hAlg : CarrierBaseChange k) (hI : ResidueMapInducedPresentationProperties k) (hRB : NormalizedClosureProperties k) (hV : NormalVarietyProperties k)
    (hX : Desingularization.LogRegularModels.IsNormalVariety X) (hξ : ξ ∈ X) (hρ : IsResidueMap ξ ρ) (m : ChartFamily X)
    (hex : ∀ i : {i : m.ι // m.A i ≤ ξ}, ∃ p', Induces ξ ρ (m.p i.1) p')
    (hvt : ∀ R ∈ X, R ≤ ξ → R ∈ m.vt) (V' : Desingularization.LogRegularModels.Model k K') (hV' : V' = restrictSpace X ρ) :
    ∀ R' ∈ V', ∀ R, LiesOverPoint X ρ R' R →
      (∀ p' ∈ (restrictedFamily hB hK hAlg hI hRB hX hξ hρ m hex hvt V' hV').presentationsAt R', ∃ p ∈ m.presAt R, Induces ξ ρ p p') ∧
      ∀ p ∈ m.presAt R, ∃ p' ∈ (restrictedFamily hB hK hAlg hI hRB hX hξ hρ m hex hvt V' hV').presentationsAt R', Induces ξ ρ p p' := by
  intro R' hR' R hBel
  have hR'' : R' ∈ restrictSpace X ρ := hV' ▸ hR'
  refine ⟨fun p' hp' => ?_, fun p hp => exists_mem_presAt_restrictFamily_induces hB hK hAlg hI hRB hV hX hξ hρ m hex hvt V' hV' hR'' hBel hp⟩
  obtain ⟨i, rfl, hRi, -⟩ := exists_eq_restrictPres_of_mem_presAt_restrictFamily hB hK hAlg hI hRB hV hX hξ hρ m hex hvt V' hV' hR'' hBel hp'
  exact ⟨m.p i.1, pres_mem_presAt_of_mem_spec m i.1 hRi, induces_restrictPres m hex i⟩

end Desingularization.SemistableReduction.BlowupFamilies.ChainFamilyStability.RestrictedFamily
