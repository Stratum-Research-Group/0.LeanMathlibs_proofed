import Desingularization.SemistableReduction.ResidueCharP.AmbientFields.AmbientField
import Desingularization.SemistableReduction.LevelModels.StableChartTheorem.ChartLifting.EmbeddedLocalUniformization
import Desingularization.SemistableReduction.LocalUniformizationMixedChar.LocalUniformizationMonomialDenominators
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.LevelIdeals
open Desingularization.SemistableReduction.TerminalPresentations Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.PositiveCharUniformization
open Desingularization.SemistableReduction.LevelSubrings (normValuation ImagesHaveExtensionProperty)

def ResidueCharResolutionImpliesLocalUniformization : Prop :=
  Desingularization.SemistableReduction.ValuedFunctionFields.LocalUniformizationMonomialDenominatorsResidueChar.{u} → ∀ p : ℕ, p.Prime → ∀ (k Ω : Type u) [Field k] [Field Ω] [Algebra k Ω] (w : Valuation Ω ℝ≥0),
    w (p : Ω) < 1 → IsAlgClosed Ω → Desingularization.SemistableReduction.TerminalPresentations.LocalUniformization.IsCompleteValuation w → Desingularization.SemistableReduction.TerminalPresentations.LocalUniformization.ChartDescent.HasMonomialLocalUniformizationOnSubfields k Ω w

theorem localUniformization_of_residueCharResolution : ResidueCharResolutionImpliesLocalUniformization.{u} := by
  intro hR p hp k Ω _ _ _ w hc _ _ K hK
  have : Fact p.Prime := ⟨hp⟩
  have hG : IsAlgClosedNontrivialCountableValued (w.comap (algebraMap k Ω)) := hK.2.1
  have hp1 : (w.comap (algebraMap k Ω)) (p : k) < 1 := by
    rw [Valuation.comap_apply, map_natCast]; exact hc
  exact Desingularization.SemistableReduction.LevelSubrings.hasMonomialLocalUniformization_of_monomialDenominators (Desingularization.SemistableReduction.LevelSubrings.affineRingDescendsToIntermediateField k Ω w)
    (Desingularization.SemistableReduction.LevelSubrings.chartLiftsToAmbient_of_centerGenerated_residueSeparable (Desingularization.SemistableReduction.LevelSubrings.chartCenterGeneratedByCoordinates k Ω w) (Desingularization.SemistableReduction.LevelSubrings.chartResidueSeparable k Ω w) (Desingularization.SemistableReduction.LevelSubrings.chartRingIsLocalizationOfFG k Ω w) (Desingularization.SemistableReduction.LevelSubrings.chartDimensionsEqInvariants k Ω w)) K hK
    (hR p k (w.comap (algebraMap k Ω)) hG hp1 K (restrictValuation w K) ⟨hK.1, fun a => rfl⟩)

def LocalUniformizationAtFiniteTypeSubfields {kk : Type u} [Field kk] (g : RankOneBase kk) (Ω : Type u) [NormedField Ω] [IsUltrametricDist Ω] [Algebra g.Eb Ω] : Prop :=
  ∀ K₀ : IntermediateField g.Eb Ω, Algebra.EssFiniteType g.Eb K₀ → ImagesHaveExtensionProperty K₀

theorem comap_normValuation_eq_valuation {kk : Type u} [Field kk] (g : RankOneBase kk) (Ω : Type u) [NormedField Ω] [IsUltrametricDist Ω]
    [Algebra g.Eb Ω] (hO : IsAmbientFieldOfGround g Ω) : (normValuation Ω).comap (algebraMap g.Eb Ω) = g.vE := by
  ext c
  have h := hO.compat c
  simpa [normValuation, NormedField.valuation_apply] using h

theorem isValuedFunctionField_restrict_of_isAmbientField {kk : Type u} [Field kk] (g : RankOneBase kk) (Ω : Type u) [NormedField Ω] [IsUltrametricDist Ω]
    [Algebra g.Eb Ω] (hO : IsAmbientFieldOfGround g Ω) (F : IntermediateField g.Eb Ω) (hF : Algebra.EssFiniteType g.Eb F) :
    Desingularization.SemistableReduction.TerminalPresentations.IsRankOneValuedFunctionField g.Eb (Desingularization.SemistableReduction.TerminalPresentations.restrictValuation (normValuation Ω) F) := by
  have hc : (Desingularization.SemistableReduction.TerminalPresentations.restrictValuation (normValuation Ω) F).comap (algebraMap g.Eb F) = g.vE := by
    rw [← comap_normValuation_eq_valuation g Ω hO]; rfl
  have hπ : (Desingularization.SemistableReduction.TerminalPresentations.restrictValuation (normValuation Ω) F) (algebraMap g.Eb F g.π) = g.vE g.π := by
    rw [← hc]; rfl
  refine ⟨hF, by rw [hc]; exact g.ground, ?_⟩
  refine ⟨algebraMap g.Eb F g.π, ?_, ?_⟩
  · rw [hπ]; exact (Valuation.ne_zero_iff _).2 g.π_ne
  · rw [hπ]; exact ne_of_lt g.π_lt

theorem normValuation_natCast_lt_one {kk : Type u} [Field kk] (g : RankOneBase kk) (Ω : Type u) [NormedField Ω] [IsUltrametricDist Ω]
    [Algebra g.Eb Ω] (hO : IsAmbientFieldOfGround g Ω) (p : ℕ) [CharP kk p] : normValuation Ω (p : Ω) < 1 := by
  have h : ((normValuation Ω).comap (algebraMap g.Eb Ω)) (p : g.Eb) < 1 := by
    rw [comap_normValuation_eq_valuation g Ω hO]; exact g.valuation_natCast_lt_one_of_charP p
  rwa [Valuation.comap_apply, map_natCast] at h

theorem localUniformizationAtFiniteTypeSubfields_of_resolution (hEL : ResidueCharResolutionImpliesLocalUniformization.{u}) (hR : Desingularization.SemistableReduction.ValuedFunctionFields.LocalUniformizationMonomialDenominatorsResidueChar.{u}) {kk : Type u} [Field kk] (g : RankOneBase kk) (Ω : Type u) [NormedField Ω]
    [IsUltrametricDist Ω] [Algebra g.Eb Ω] (p : ℕ) (hp : p.Prime) [CharP kk p] (hO : IsAmbientFieldOfGround g Ω) : LocalUniformizationAtFiniteTypeSubfields g Ω := by
  intro K₀ hK Q
  refine hEL hR p hp g.Eb Ω (normValuation Ω) (normValuation_natCast_lt_one g Ω hO p) hO.algc hO.cpl Q.fieldRange (isValuedFunctionField_restrict_of_isAmbientField g Ω hO _ ?_)
  exact (Algebra.EssFiniteType.iff_of_algEquiv (AlgEquiv.ofInjectiveField Q)).1 hK

end Desingularization.SemistableReduction.LevelIdeals
