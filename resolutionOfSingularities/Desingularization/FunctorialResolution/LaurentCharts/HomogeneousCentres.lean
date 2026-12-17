import Desingularization.FunctorialResolution.FiberPointConstruction.CanonicalChains
import Desingularization.FunctorialResolution.FiberPointConstruction.ChainData
import Desingularization.FunctorialResolution.FiberPointConstruction.ChartGenerators.FiniteType
import Desingularization.FunctorialResolution.FiberPointConstruction.ChartGenerators.IntegralClosureMembership
import Desingularization.FunctorialResolution.GoodSetups.ChartRegularityAwayFromCentre
import Desingularization.FunctorialResolution.GoodSetups.Definitions
import Desingularization.FunctorialResolution.GradedLaurentCharts.ChartChains
import Desingularization.FunctorialResolution.LaurentCharts.ArcsToLaurentData
import Desingularization.FunctorialResolution.LaurentCharts.HomogeneousChainConditions
import Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGenerators.HomogeneousGenerators
import Desingularization.FunctorialResolution.NormalizedBlowupCharts.TwoBlowupRegularity.ChainSetups
import Desingularization.FunctorialResolution.NormalizedReesAlgebra.Definitions
import Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.ReesPieces
import Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.WeightedCentres
import Desingularization.FunctorialResolution.NormalizedReesAlgebra.HomogeneousSubmodules.MonomialClosedness
import Desingularization.FunctorialResolution.NormalizedReesAlgebra.HomogeneousSubmodules.WeightedCentrePolynomials
import Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.SmoothnessAwayFromChartVariable
import Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule.PrincipalizationInputs
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
namespace Desingularization.FunctorialResolution.LaurentCharts.HomogeneousCentres
universe u

section

open AlgebraicGeometry
open scoped Pointwise

noncomputable section

attribute [local instance] _root_.Desingularization.FunctorialResolution.GoodSetups.globalSectionsAlgebra

private theorem homogeneous_generators_of_goodSetup {k : Type u} [Field k] {s j : ℕ} {R : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule k s j} {W : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s} {w : W.variety.X}
    (G : _root_.Desingularization.FunctorialResolution.GoodSetups.GoodSetup R W w) :
    letI := G.isDomain
    ∃ (mc : ℕ) (cc : Fin mc → _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField Γ(W.variety.X, ⊤) G.rank),
      Submodule.span Γ(W.variety.X, ⊤) (Set.range cc) = _root_.Desingularization.FunctorialResolution.FiberPointConstruction.goodSetupSubmodule G * (_root_.Desingularization.FunctorialResolution.FiberPointConstruction.goodSetupSubmodule G * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.singularLocusIdeal R W)) ∧ (∀ i, IsUnit (cc i)) ∧
      (∀ i, ∃ c ∈ _root_.Desingularization.FunctorialResolution.FiberPointConstruction.goodSetupSubmodule G, ∃ c' ∈ _root_.Desingularization.FunctorialResolution.FiberPointConstruction.goodSetupSubmodule G * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.singularLocusIdeal R W), cc i = c * c') ∧ (∀ i, _root_.Desingularization.FunctorialResolution.LaurentCharts.IsHomogeneousFraction (cc i)) ∧
      ∀ (mn : Fin mc → ℕ) (nnG : ∀ i, Fin (mn i) → _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField Γ(W.variety.X, ⊤) G.rank) (mJ : ∀ i, Fin (mn i) → ℕ)
        (JG : ∀ i l, Fin (mJ i l) → _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField Γ(W.variety.X, ⊤) G.rank),
        _root_.Desingularization.FunctorialResolution.FiberPointConstruction.IsPrincipalOnCharts G.baseIdeal (⟨mc, cc, mn, nnG, mJ, JG⟩ : _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ChainData _ _) := by
  letI : IsDomain Γ(W.variety.X, ⊤) := G.isDomain
  have : IsAffine W.variety.X := G.isAffine
  have : Algebra.FiniteType k Γ(W.variety.X, ⊤) := _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ChartGenerators.finiteType_sections W
  have : IsNoetherianRing Γ(W.variety.X, ⊤) := Algebra.FiniteType.isNoetherianRing k _
  refine G.isGoodBase.2.2.2.2.1.1.elim fun 𝔧 h𝔧 => ?_
  have hE : _root_.Desingularization.FunctorialResolution.FiberPointConstruction.goodSetupSubmodule G = _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal G.baseIdeal * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.weightedMonomialSubmodule (𝔧 * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.singularLocusIdeal R W) G.baseIdeal G.componentIdeal G.degree := by
    unfold _root_.Desingularization.FunctorialResolution.FiberPointConstruction.goodSetupSubmodule _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.weightedMonomialSubmodule
    rw [h𝔧, pow_one, pow_one, mul_assoc G.baseIdeal 𝔧, _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ChartGenerators.ofIdeal_mul, mul_assoc (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal G.baseIdeal)]
  have hE0 : (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.weightedMonomialSubmodule (r := G.rank) (𝔧 * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.singularLocusIdeal R W) G.baseIdeal G.componentIdeal G.degree).FG := _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.weightedCenter_fg _ _ _ _
  have hEfg : (_root_.Desingularization.FunctorialResolution.FiberPointConstruction.goodSetupSubmodule G).FG := _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.weightedCenter_fg _ _ _ _
  have h1 := _root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGenerators.exists_homogeneous_generators (r := G.rank) (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.HomogeneousSubmodules.polynomialOfIdeal G.baseIdeal) (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.HomogeneousSubmodules.isMonomialClosed_polynomialOfIdeal _)
    (by rw [_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.HomogeneousSubmodules.map_polynomialOfIdeal]; exact _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.ofIdeal_fg _)
  have h2 := _root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGenerators.exists_homogeneous_generators (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.HomogeneousSubmodules.weightedCenterPolynomial (𝔧 * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.singularLocusIdeal R W) G.baseIdeal G.componentIdeal G.degree) (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.HomogeneousSubmodules.isMonomialClosed_weightedCenterPolynomial _ _ _ _)
    (by rw [_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.HomogeneousSubmodules.map_weightedCenterPolynomial]; exact hE0)
  have h3 := _root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGenerators.exists_homogeneous_generators (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.HomogeneousSubmodules.weightedCenterPolynomial (G.chartIdeal ^ 1 * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.singularLocusIdeal R W ^ 1) G.baseIdeal G.componentIdeal G.degree * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.HomogeneousSubmodules.polynomialOfIdeal (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.singularLocusIdeal R W))
    (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.HomogeneousSubmodules.isMonomialClosed_mul (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.HomogeneousSubmodules.isMonomialClosed_weightedCenterPolynomial _ _ _ _) (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.HomogeneousSubmodules.isMonomialClosed_polynomialOfIdeal _))
    (by rw [map_mul, _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.HomogeneousSubmodules.map_weightedCenterPolynomial, _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.HomogeneousSubmodules.map_polynomialOfIdeal]; exact hEfg.mul (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.ofIdeal_fg _))
  rw [_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.HomogeneousSubmodules.map_polynomialOfIdeal] at h1
  rw [_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.HomogeneousSubmodules.map_weightedCenterPolynomial] at h2
  rw [map_mul, _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.HomogeneousSubmodules.map_weightedCenterPolynomial, _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.HomogeneousSubmodules.map_polynomialOfIdeal] at h3
  letI : Field (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField Γ(W.variety.X, ⊤) G.rank) := FractionRing.field _
  refine h1.elim fun s1 hs1 => h2.elim fun s2 hs2 => h3.elim fun s3 hs3 => ?_
  have H := _root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGenerators.exists_unit_generators G.baseIdeal _ (_root_.Desingularization.FunctorialResolution.FiberPointConstruction.goodSetupSubmodule G * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.singularLocusIdeal R W)) _root_.Desingularization.FunctorialResolution.LaurentCharts.IsHomogeneousFraction (fun _ _ => _root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGenerators.isHomogeneous_mul)
    s1 hs1.1 hs1.2 s2 hs2.1 hs2.2 s3 hs3.1 hs3.2
  rw [← hE] at H
  exact H

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.homogeneous_unit_chain_data_of_regularity (hXX : _root_.Desingularization.FunctorialResolution.GoodSetups.NormalizedBlowupChartRegularOffCenter.{u}) (hSm : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ReesChartSmoothOffBoundary.{u}) : _root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousChainRegularAndPrincipal.{u} := by
  intro k _ _ p _ _ s j R W w G
  refine ⟨_root_.Desingularization.FunctorialResolution.NormalizedBlowupCharts.TwoBlowupRegularity.finiteType_sections W G.isAffine, _root_.Desingularization.FunctorialResolution.NormalizedBlowupCharts.TwoBlowupRegularity.isReduced_sections W, ?_⟩
  refine (homogeneous_generators_of_goodSetup G).elim fun mc h => h.elim fun cc hcc => ?_
  exact ⟨mc, cc, hcc.1, hcc.2.1, hcc.2.2.2.1, fun mn nnG mJ JG hOKS hReg =>
    ⟨_root_.Desingularization.FunctorialResolution.NormalizedBlowupCharts.TwoBlowupRegularity.exists_chain_of_goodSetup hXX hSm G cc hcc.1 hcc.2.1 hcc.2.2.1 mn nnG mJ JG (hcc.2.2.2.2 mn nnG mJ JG) hOKS hReg,
      hcc.2.2.2.2 mn nnG mJ JG⟩⟩

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.homogeneous_unit_chain_data : _root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousChainRegularAndPrincipal.{u} :=
  _root_.Desingularization.FunctorialResolution.LaurentCharts.homogeneous_unit_chain_data_of_regularity _root_.Desingularization.FunctorialResolution.GoodSetups.normalized_blowup_chart_regular_off_center _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.smooth_away_chartVariable

end

end

end Desingularization.FunctorialResolution.LaurentCharts.HomogeneousCentres
