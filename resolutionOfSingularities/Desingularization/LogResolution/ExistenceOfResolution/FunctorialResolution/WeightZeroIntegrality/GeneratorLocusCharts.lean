import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.SupportComplementCharts
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.WeightSpaces
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.WeightSpanOfCharts
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousIntegralClosure.HomogeneityConditions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizationUniqueness.NormalityFromStalks
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.NormalSchemeSections
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupLifting.EffectiveCartierPullback
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.NormalizedBlowupIso
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.Defs
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.GeneratorLocus
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.GradingOnNormalizedBlowup
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowBlowupRegularity.ColoredRegularity
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.EmbeddedSetup
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.EmbeddedSetupSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.NormalizedBlowupComposition.BlowupAffineCharts
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.NormalizedBlowupComposition.BlowupAffineChartsSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.DescentDatum
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.DescentDatumSupplement
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.GeneratorLocusCharts
open AlgebraicGeometry CategoryTheory

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.generatorLocus_isAffine_mem_charts {X W : Scheme.{u}} [IsLocallyNoetherian X] (g : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.Grading X) (hg : g.IsGradedCover) (hXn : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsNormalScheme X)
    (I : X.IdealSheafData) (hI : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousIntegralClosure.IsHomogeneousIdeal g I) (π : W ⟶ X) (hN : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsNormalizedBlowup π I) (U : X.affineOpens)
    (hU : U ∈ g.St) {a : Γ(X, U.1)} (ha : a ∈ I.ideal U) {d : ℤ} (had : a ∈ g.wt U d) :
    ∃ hA : IsAffineOpen (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.generatorLocus π I U.1 a), (⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.generatorLocus π I U.1 a, hA⟩ : W.affineOpens) ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.gradedOpens π g (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.supportComplement I) := by
  have hEC := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupLifting.isEffectiveCartier_comap_of_isNormalizedBlowup hN
  have hN' := hN
  obtain ⟨B, b, ν, hb, hνb, hfin, hWn, UB, -, hiso, hdense⟩ := hN'
  subst hνb
  haveI := hfin
  have : IsReduced W := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.isReduced_of_isNormalScheme hWn
  have hsep : IsSeparated (ν ≫ b) := by
    have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowBlowupRegularity.isProper_of_isNormalizedBlowup hN
    infer_instance
  have H : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.IsModificationOver (ν ≫ b) g (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.supportComplement I) :=
    { grading_ok := hg
      isIso_restrict := fun U hU => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.isIso_restrict_of_isNormalizedBlowup_of_isNormal hN U
        (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizationUniqueness.isNormal_opens_of_stalks U (fun x _ => hXn x)) (fun x hx => hU hx)
      eq_zero_of_restrict_eq_zero := fun V c hc => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.eq_zero_of_restrict_eq_zero hb UB hiso hdense (fun x => by
        obtain ⟨U, -, hx⟩ := hg.1 x
        exact ⟨U, hx⟩) V c hc
      isSeparated := hsep }
  obtain ⟨DB⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.nonempty_blowupAffineCharts hb U
  have heq : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.generatorLocus (ν ≫ b) I U.1 a = ν ⁻¹ᵁ DB.Bc a := by
    rw [le_antisymm (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.generatorLocus_comp_le_preimage ν b I U a ha hb.1 hEC) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.preimage_generatorLocus_le_comp ν b I U.1 a), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.generatorLocus_eq_blowupChart DB ha]
  have hA : IsAffineOpen (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.generatorLocus (ν ≫ b) I U.1 a) := by
    rw [heq]
    exact (DB.aff a ha).preimage ν
  refine ⟨hA, ?_⟩
  have hmem := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.chart_mem_gradedOpens H hWn UB hiso hdense hI hU DB ha had
  have hE : (⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.generatorLocus (ν ≫ b) I U.1 a, hA⟩ : W.affineOpens) = ⟨ν ⁻¹ᵁ DB.Bc a, (DB.aff a ha).preimage ν⟩ :=
    Subtype.ext heq
  rw [hE]
  exact hmem

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.GeneratorLocusCharts
