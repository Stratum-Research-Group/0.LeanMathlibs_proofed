import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.ChartAndBlowupAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.UnitRadiusQuotient
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.LogBlowupComposition
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.LogStepPreservation
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.RadiusTorsorBlowupTower
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.UntiltSeminorms.ToricExtensionFoundations
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.TorusFrames.WindowCenterCondition
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.WindowProperty end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.WindowProperty

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls
open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
universe u

namespace LogStepPreservation
open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.WindowProperty
open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.RadiusTorsorTower Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.LogBlowupTower

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.LogStepPreservation.faithfulSMul_field {B : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SncBase k K} {T : CubeTower B.F} {i r₀ : ℕ} [FaithfulSMul k K] (D : RadiusTorsorTower.RadiusTorsorFrame T i r₀) :
    FaithfulSMul k D.K₂ := by
  rw [faithfulSMul_iff_algebraMap_injective, IsScalarTower.algebraMap_eq k K D.K₂]
  exact (algebraMap K D.K₂).injective.comp (FaithfulSMul.algebraMap_injective k K)

end

section
variable (k : Type u) [CommRing k] [IsLocalRing k] (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p]
  (red : k →+* κ) {eb nb : ℕ} (sb : Fin eb → k) (tb : Fin nb → k) (φ : k →+* k)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.LogStepPreservation.centerStep_of_windowProperty (hFN : FiniteNormalization k) (hWin : WindowPropositionWithoutLevelIdeals k p κ red sb tb φ) : CenterStepAtEveryLevel k p κ red sb tb φ := by
  intro hBR K _ _ _ O _ _ _ V B T hG hGV hBO i r₀ D I _hI Vb W hlev
  have := baseProperty_of_frobeniusLiftBase hBR hFN
  have := faithfulSMul_field D
  obtain ⟨hAC, hBoundedSeminormsArePullbacks, hCy, hRC, hBE⟩ := hGV
  obtain ⟨-, hWH, -, hst⟩ := hlev
  have hprem : WindowPremises k p κ tb (BaseBoundaryVariety.baseInvertibleBoundaryVariety hBO) (some B.N) V := ⟨hBO.2.2,
    fun N hN => by obtain rfl := Option.some_injective _ hN; exact ⟨B.N_pos, B.snc⟩, hBoundedSeminormsArePullbacks, hCy, hRC⟩
  have hwin := hWin hBR K D.K₂ (BaseBoundaryVariety.baseInvertibleBoundaryVariety hBO) (some B.N) (i+1) D.X2 O V hprem (BaseBoundaryVariety.boundaryContainsParameters_frameOverBase (ModelAxioms.chartAxioms k) hBO.2.1 D.X2) (hBE (i+1) D.K₂ D.X2) hAC W (pullback Vb (RadiusTorsorTower.radiusVarIdeal D)) r₀ hWH
  obtain ⟨Dx, J, hDx, hJst, hJeq⟩ := hwin.1 _ hst
  obtain ⟨I', hI'st, hI'snc, hI'k⟩ := hwin.2.2.2 J hJst
  obtain ⟨Wm, hWm, hWWm⟩ := hWH.1
  have hvar : W.Nonempty → IsNormalVariety W := fun hne => (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.TorusFrameDescent.isNormalVariety_of_isOpenSubspace (ModelAxioms.varietyProperties k) (ModelAxioms.modelProperties k) hWm hWWm hne).1
  have hopen : IsOpenSubspace (normalizedBlowup W I') (normalizedBlowup W I') ∧ D.X2.F.G.IsCoveredByHomogeneousCharts (normalizedBlowup W I') := by
    by_cases hne : W.Nonempty
    · have hn := (ModelAxioms.normalizedBlowupProperties k).var (hvar hne) hI'st.1
      exact ⟨Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.TorusFrameDescent.isOpenSubspace_self (ModelAxioms.varietyProperties k) hn.1, hn.2.2.2 D.X2.F.G hWH.2.2.1 hI'st.2.1⟩
    · rw [normalizedBlowup_eq_empty hne]
      exact ⟨⟨le_rfl, fun _ h => h.elim⟩, fun _ h => h.elim⟩
  refine ⟨I', J, Dx, ⟨hI'st, hopen.1, hopen.2, fun R hR => (hI'snc R hR).1, hDx, hJst, hJeq⟩,
    fun R hR => (hI'snc R hR).2, hI'k, ?_⟩
  rintro w hw ⟨R, hR, hc⟩
  exact Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.TorusFrameDescent.exists_isCentredAt_normalizedBlowup (ModelAxioms.normalizedBlowupProperties k) (ModelAxioms.modelProperties k) hWm hWWm hWH.2.2.1 ⟨hI'st.1, hI'st.2.1, hI'st.2.2.1⟩ hw.1 hR hc
end

end LogStepPreservation
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls
