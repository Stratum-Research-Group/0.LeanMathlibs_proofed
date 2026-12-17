import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.StableIdeals.GoodLocus
import Desingularization.SemistableReduction.ImmediateRadicialExtensions.EmbeddedLocalUniformization
import Desingularization.SemistableReduction.FamilyLocalUniformization.PositiveCharacteristicResolution.LogBlowupsAndTaylorMaps
import Desingularization.SemistableReduction.FamilyLocalUniformization.LogChartAlgebra.ToricResolution
import Desingularization.SemistableReduction.SeriesFamilies.CodimAtEveryPoint
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.ChartPresentations.VerticalResolution.StabilityAndChainProperties
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels
universe u

theorem monomialIdealClosure_isStable (p : ℕ) [Fact p.Prime] (kk : Type u) [Field kk] [IsAlgClosed kk] [CharP kk p] : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.MonomialCloseUpStable kk := by
  intro B V J hVo hVinv hVne hJ hJc hJm
  have hE := Desingularization.SemistableReduction.strong_embedded_local_uniformization kk p 0
  have hId := Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.idealSheafAxioms kk
  have hStabilityProperties := Desingularization.SemistableReduction.FamilyLocalUniformization.BlowupFamilies.SemistableHypotheses.StabilityPropertyDerivation.stabilityProperties kk p 0 hE
  have hT := Desingularization.SemistableReduction.FamilyLocalUniformization.LocalRefinement.LogRegularChartPropositions.hasTorusPresentations kk p 0 hE
  have hXX : Desingularization.LogRegularModels.IsOpenSubspace B.F.X B.F.X := Desingularization.SemistableReduction.BallFamilies.CodimensionBounds.isOpenIn_self B.F
  have hMX : B.F.IsNormalizedBlowupModel B.F.X := Desingularization.SemistableReduction.FamilyLocalUniformization.LocalRefinement.LogRegularChartPropositions.isModel_self kk p 0 hE _ _ B.F
  have hVv : Desingularization.LogRegularModels.IsNormalVariety V :=
    Desingularization.SemistableReduction.FamilyLocalUniformization.LocalRefinement.LogRegularChartPropositions.isVariety_of_isOpen kk p 0 hE _ V B.F.X B.F.var hVo hVne
  have hpull : ∀ R ∈ V, Desingularization.LogRegularModels.pullback B.F.X B.F.π R = B.F.π R :=
    fun R hR => hId.pull_self B.F.var B.F.idl (hVo.1 hR)
  have hJm' : ∀ R ∈ V, Desingularization.LogRegularModels.IsMonomialIdeal (Desingularization.LogRegularModels.pullback B.F.X B.F.π) J R := by
    intro R hR
    have h := hJm R hR
    simp only [Desingularization.LogRegularModels.IsMonomialIdeal, Desingularization.LogRegularModels.monomials] at h ⊢
    rw [hpull R hR]
    exact h
  have hs1 : Desingularization.SemistableReduction.BlowupFamilies.ChainFamilyStability.IsStrictlyStable B.c V J := hStabilityProperties.mono B.c hMX hXX B.F.inv V J hVo hJ hJm'
  have hs2 : Desingularization.SemistableReduction.BlowupFamilies.ChainFamilyStability.IsStrictlyStable B.c B.F.X (Desingularization.LogRegularModels.extendByClosure V J) := hStabilityProperties.close B.c B.F.var B.F.inv hVv hs1
  have hSSt : Desingularization.SemistableReduction.BlowupFamilies.StableClosureSnc.IsStrictlyStable B.c (Desingularization.LogRegularModels.extendByClosure V J) := fun R hR q hq => hs2.2 R hR q hq
  have hinv : B.F.G.IsInvariantIdeal V J :=
    (hT.invIdl_iff B.c.isTor hVinv hJ).2 fun R hR => hs1.2 R hR _ (Or.inl rfl)
  have hQ : B.F.IsAdmissibleIdeal V J := ⟨hJ, hinv, fun R hR => by rw [hpull R hR]; exact hJc R hR⟩
  have hcu := (Desingularization.SemistableReduction.FamilyLocalUniformization.LocalRefinement.LogRegularChartPropositions.closureExtendsIdeal kk p 0 hE) _ _ B.F B.F.X V J hMX hVo hVne hVinv hQ
  have hcos : Desingularization.LogRegularModels.IsCosupportedIn B.F.X (Desingularization.LogRegularModels.extendByClosure V J) B.F.π := fun R hR => by
    have h := hcu.1.2.2 R hR
    rwa [hId.pull_self B.F.var B.F.idl hR] at h
  exact ⟨(Desingularization.SemistableReduction.FamilyLocalUniformization.BlowupFamilies.SemistableHypotheses.StabilityPropertyDerivation.strictStabilityProperties kk p 0 hE B).1 _ hs2.1 hcos hSSt, hSSt⟩

end Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
