import Desingularization.SemistableReduction.PolydiscInvariance.BallHenselization
namespace Desingularization.SemistableReduction.CubeTranslations
universe u

theorem ballsAndStandardEtaleFormsExist (k : Type u) [Field k] : BallsAndStandardEtaleFormsExist k := by
  intro K _ _ σ _ x ε hs ht hε
  exact ⟨ScaledBallCarried.exists_isCoordinateBall x ε hs ht hε, fun A hA hAF hxA => ScaledBallCarried.exists_isStandardEtale_integral_extension x hs ht A hA hAF hxA⟩

theorem scaledBallCarried (k : Type u) [Field k] : ScaledBallCarried k := by
  intro K _ _ σ _ q x ε A h hB hA hStd
  obtain ⟨θ, g, hgm, hgP, hgθ, hθA, hxA, h0, ⟨h', hh'B, hhh⟩, hden⟩ := hStd
  have D : ScaledBallCarried.SimpleRootPresentation (k := k) x θ g h h' := ⟨hgm, hgP, hgθ, h0, hh'B, hhh⟩
  obtain ⟨s, rfl⟩ := hA
  obtain ⟨m, hm⟩ := ScaledBallCarried.exists_pow_mul_mem_of_forall_finset _ D.mem_adjoin s (fun z hz => hden z (Algebra.subset_adjoin hz))
  refine ⟨m + 3, fun N hN => ⟨fun f hf => ScaledBallCarried.compRescale_pow_mem_mvPowerSeriesCoeffIn_adjoin q hB.1 x ε hB.2.2.2.1 s D hθA hxA m hm N (by omega) f hf, ?_⟩⟩
  intro K' _ _ i v R' hV _ S hSR hu
  refine ⟨ScaledBallCarried.exists_isScaledExtension q hB.1 i v hV, fun ψ hψ => ?_⟩
  have Cx : ScaledBallCarried.SimpleRootRescaleData q x ε θ g h h' s m N i v ψ := ⟨hB.1, hB.2.2.2.1, D, hθA, hxA, hm, hN, hV, hψ⟩
  exact ⟨Cx.inHenselization R' hSR hu, Cx.coeff_div_mem_adjoin, Cx.mapsToUnitMultiple, fun f hf hf0 hhf => Cx.mapsToUnitMultiple_of_div_mem hf hf0 hhf⟩

end Desingularization.SemistableReduction.CubeTranslations
