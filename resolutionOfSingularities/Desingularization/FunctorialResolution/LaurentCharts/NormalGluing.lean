import Desingularization.FunctorialResolution.FiberPointConstruction.ChainData
import Desingularization.FunctorialResolution.GoodSetups.Definitions
import Desingularization.FunctorialResolution.GradedLaurentCharts.ChainData
import Desingularization.FunctorialResolution.GradedLaurentCharts.ChartChains
import Desingularization.FunctorialResolution.LaurentCharts.ChainSettings
import Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGluing.GluingHomogeneousElements
import Desingularization.FunctorialResolution.NormalizedReesAlgebra.Definitions
import Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule.PrincipalizationInputs
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
namespace Desingularization.FunctorialResolution.LaurentCharts.NormalGluing
universe u

section

open AlgebraicGeometry AddMonoidAlgebra

attribute [local instance] _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.algebraFunctionField

private theorem exists_glued_generators_of_setup {k : Type u} [Field k] {s j : ℕ} (R : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule k s j) (W : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s) {w : W.variety.X}
    (G : _root_.Desingularization.FunctorialResolution.GoodSetups.GoodSetup R W w) [hd : IsDomain Γ(W.variety.X, ⊤)] (C : _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ChainData Γ(W.variety.X, ⊤) (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField Γ(W.variety.X, ⊤) G.rank))
    (hC : _root_.Desingularization.FunctorialResolution.LaurentCharts.HasChainSetting R W G C) (O : Subalgebra k (FractionRing Γ(W.variety.X, ⊤))) (l : Fin G.rank → FractionRing Γ(W.variety.X, ⊤))
    (hA : _root_.Desingularization.FunctorialResolution.LaurentCharts.IsAdmissibleChart R W G O l) : ∃ Gn, _root_.Desingularization.FunctorialResolution.LaurentCharts.IsGluedSecondGeneratorSet R W G C O l Gn := by
  obtain ⟨La, Ls, Lb, Le, N, e, hS⟩ := hC
  obtain ⟨c, s', α, δ, Of, φ, hc, hs, hα, hδ, hcm, hsm, hαm, hδm, hup, hlow, hφ, hφ0, hO, hl⟩ := hA.1
  exact _root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGluing.exists_glued_chart_generators C (G.chartIdeal ^ 1 * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.singularLocusIdeal R W ^ 1) G.baseIdeal (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.singularLocusIdeal R W) G.componentIdeal G.degree hS.1.1 hS.2.2.2.1 c s' α δ Of φ
    hc hs hα hδ hcm hsm hαm hδm hup hlow hφ hφ0 O hO l hl

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.exists_glued_generators : _root_.Desingularization.FunctorialResolution.LaurentCharts.GluedSecondGeneratorsExist.{u} := by
  intro k _ _ p _ _ s j R W w G
  exact fun C hC O l hA => exists_glued_generators_of_setup (hd := G.isDomain) R W G C hC O l hA

end

end Desingularization.FunctorialResolution.LaurentCharts.NormalGluing
