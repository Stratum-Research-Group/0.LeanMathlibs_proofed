import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.WeightedPowerSumHenselization
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls
universe u

theorem existsBallAndStandardEtale (k : Type u) [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] : ExistsBallAndStandardEtale vk := by
  intro K _ _ σ _ x ε hs ht hε
  exact ⟨ScaledBallCarried.exists_isTranslationBall x ε hs ht hε, fun A hA hAF hxA => ScaledBallCarried.exists_integral_isStandardEtale_of_isSeparablyGenerated x hs ht A hA hAF hxA⟩

theorem scaledBallCarried (k : Type u) [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] : ScaledBallCarried vk := by
  intro K _ _ σ _ q Sg x ε A h hB hqL hA hSA hR hStd
  obtain ⟨θ, g, hgm, hgP, hgθ, hθA, -, h0, ⟨h', hh'B, hhh⟩, hden⟩ := hStd
  have hK := ScaledBallCarried.mapsCoeffsInto_adjoin_of_mul_eq_polynomial q Sg hR
  have D : ScaledBallCarried.MonicRootData (k := k) Sg θ g h h' := ⟨hgm, hgP, hgθ, h0, hh'B, hhh⟩
  obtain ⟨s, rfl⟩ := hA
  obtain ⟨m, hm⟩ := ScaledBallCarried.exists_pow_mul_mem_of_forall_exists _ D.mem_adjoin_insert s (fun z hz => hden z (Algebra.subset_adjoin hz))
  refine ⟨m + 3, fun N hN => ⟨fun f hf => ScaledBallCarried.rescaleComp_pow_mem_mvPowerSeriesCoeffsIn_adjoin q hB.1 Sg hK s D hθA hSA m hm N (by omega) f hf, ?_⟩⟩
  intro K' _ _ i v R' hV _ S hSR hu
  refine ⟨ScaledBallCarried.exists_isScaledExtension q hB.1 i v hV, fun ψ hψ => ?_⟩
  have Cx : ScaledBallCarried.RescaledExtensionHypotheses q Sg θ g h h' s m N i v ψ := ⟨hB.1, hK, D, hθA, hSA, hm, hN, hV, hψ, hR⟩
  exact ⟨Cx.isInHenselization R' hSR hu hqL, Cx.coeff_map_div_mem_adjoin, Cx.scalesByUnit_div_pow, fun f hf hf0 hhf => Cx.scalesByUnit_map_of_div_mem hf hf0 hhf⟩

end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls
