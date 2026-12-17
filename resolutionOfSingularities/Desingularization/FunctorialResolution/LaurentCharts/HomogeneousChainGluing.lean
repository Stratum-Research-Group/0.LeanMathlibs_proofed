import Desingularization.FunctorialResolution.FiberPointConstruction.CanonicalChains
import Desingularization.FunctorialResolution.FiberPointConstruction.PolygonReesData.PolynomialReesDomains
import Desingularization.FunctorialResolution.FiberPointConstruction.PolynomialReesData.PolynomialReesDatum
import Desingularization.FunctorialResolution.GoodSetups.Definitions
import Desingularization.FunctorialResolution.GradedLaurentCharts.ChartChains
import Desingularization.FunctorialResolution.GroupoidQuotient.QuotientConditions
import Desingularization.FunctorialResolution.GroupoidSmoothness.JetPresentation.BigradedDataAndJets
import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ReesData
import Desingularization.FunctorialResolution.JetTubes.JetSetup.Defs
import Desingularization.FunctorialResolution.LaurentCharts.HomogeneousChainConditions
import Desingularization.FunctorialResolution.LaurentCharts.WeightedMonomialSpans
import Desingularization.FunctorialResolution.NormalizedReesAlgebra.Definitions
import Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule.PrincipalizationInputs
import Desingularization.FunctorialResolution.SncCharts.NormalCrossingsGluing.TubeChartBlowups
import Desingularization.FunctorialResolution.SquareRootCharts.ChainNormalCrossings.ChainPieces
import Desingularization.FunctorialResolution.SquareRootCharts.ChainNormalCrossings.FullPieceClosure
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
namespace Desingularization.FunctorialResolution.LaurentCharts.HomogeneousChainGluing
universe u

section

open AlgebraicGeometry CategoryTheory

attribute [local instance] _root_.Desingularization.FunctorialResolution.GoodSetups.globalSectionsAlgebra

set_option maxHeartbeats 800000 in
theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.exists_homogeneous_chain_of_ingredients : _root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousChainExistsOfParts.{u} := by
  intro hY h1 hFF h6a hY3 hT h3a h3b h6b hPS hSn k _ _ p _ _ s j R W w G
  have _ : _root_.Desingularization.PerfectBaseField k := _root_.Desingularization.PerfectBaseField.of_perfectField k
  have _ : IsDomain Γ(W.variety.X, ⊤) := G.isDomain
  obtain ⟨q, m, dom, S, T6, wt, hIeq, hwt⟩ := G.hasSetupPackage
  have hρ : _root_.Desingularization.FunctorialResolution.GroupoidQuotient.IsRepresentation S.ρ := S.quotient.2.2.1
  have hb3 := h3b k p s j R W w G
  have _ : Algebra.FiniteType k Γ(W.variety.X, ⊤) := hb3.1
  have _ : IsReduced Γ(W.variety.X, ⊤) := hb3.2.1
  have hcd3 : ∀ (n n' : ℕ) (m₁ m₂ : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField Γ(W.variety.X, ⊤) G.rank) (h₁ : m₁ ∈ G.reesData.piece (n + 1, 0))
      (h₂ : m₂ ∈ G.reesData.piece (0, n' + 1)),
      Ideal.map (algebraMap Γ(W.variety.X, ⊤) (G.reesData.Chart h₁ h₂)) G.reesData.baseIdeal = Ideal.span {G.reesData.chartParameter h₁ h₂} := by
    intro n n' m₁ m₂ h₁ h₂
    rw [G.isPolynomialReesData.1]
    exact (hT Γ(W.variety.X, ⊤) G.chartIdeal G.baseIdeal (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.singularLocusIdeal R W) G.componentIdeal G.degree 1 1 le_rfl le_rfl G.reesData G.isPolynomialReesData n n' m₁ m₂ h₁ h₂).2
  obtain ⟨F, ι, Λ, hι, hΛ, Ach, ci, cj, hh, J, k₀, d, hP, hFπ, hMap⟩ :=
    h1 k p Γ(W.variety.X, ⊤) (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField Γ(W.variety.X, ⊤) G.rank) G.reesData q m S T6 hρ hY3
      (hY k p Γ(W.variety.X, ⊤) (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField Γ(W.variety.X, ⊤) G.rank) G.reesData q m S T6 hρ hcd3)
  have hPB := G.isGoodBase.2.2.2.2.1
  have hR : _root_.Desingularization.FunctorialResolution.GoodSetups.IsReesDatum G.reesData (_root_.Desingularization.FunctorialResolution.FiberPointConstruction.goodSetupSubmodule G) (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.singularLocusIdeal R W) :=
    _root_.Desingularization.FunctorialResolution.FiberPointConstruction.reesDatum_polynomialRees_of_domain (k := k) G.isPolynomialReesData hPB.2.2.2.2.2.2.2.1 hPB.2.2.2.2.2.2.2.2.1 hPB.2.2.2.2.2.2.2.2.2.1
  have hSp : _root_.Desingularization.FunctorialResolution.GoodSetups.SplitsAlong G.reesData (_root_.Desingularization.FunctorialResolution.GoodSetups.weightSubmodule Γ(W.variety.X, ⊤) G.rank) :=
    (hPS k Γ(W.variety.X, ⊤) G.baseIdeal G.chartIdeal (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.singularLocusIdeal R W) G.componentIdeal G.degree G.reesData G.isPolynomialReesData).1
  obtain ⟨mc, cc, hspan, hunit, hhom, H⟩ := hb3.2.2
  obtain ⟨mn, nnG, mJ, JG, c1, c2, c3, c4, c5, c6, c7, c8⟩ :=
    h3a k p Γ(W.variety.X, ⊤) G.rank hb3.1 hb3.2.1 (_root_.Desingularization.FunctorialResolution.FiberPointConstruction.goodSetupSubmodule G) (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.singularLocusIdeal R W) G.reesData q m S T6 hρ F ι Λ Ach ci cj
      hh J k₀ d {G.relativeDimension} (fun _ => 1) hR
      (_root_.Desingularization.FunctorialResolution.FiberPointConstruction.PolynomialReesData.span_units_eq_of_field _root_.Desingularization.FunctorialResolution.FiberPointConstruction.PolynomialReesData.isUnit_of_ne_zero_monomialFractionField _)
      (_root_.Desingularization.FunctorialResolution.FiberPointConstruction.PolynomialReesData.span_units_eq_of_field _root_.Desingularization.FunctorialResolution.FiberPointConstruction.PolynomialReesData.isUnit_of_ne_zero_monomialFractionField _)
      (_root_.Desingularization.FunctorialResolution.LaurentCharts.span_homogeneous_weightedMonomialSubmodule _ _ _ _) (_root_.Desingularization.FunctorialResolution.FiberPointConstruction.isDimensionDecomposition_singleton k G.reesData G.hasRelativeDimension) hFF hP hSp hIeq wt hwt mc cc hspan hunit hhom
  have hC := H mn nnG mJ JG c1 c3
  exact ⟨⟨mc, cc, mn, nnG, mJ, JG⟩, hC.1, hC.2,
    h6b k p s j R W w G q m S T6 hρ F ι Λ Ach ci cj hh J k₀ d ⟨mc, cc, mn, nnG, mJ, JG⟩ (le_of_eq hIeq)
      (h6a k p Γ(W.variety.X, ⊤) (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField Γ(W.variety.X, ⊤) G.rank) G.reesData q m S T6 hρ F ι Λ Ach ci cj hh J k₀ d hP) hP hC.1 c2 c4 c5 c6,
    ⟨hhom, c7, c8⟩,
    hSn k p Γ(W.variety.X, ⊤) (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField Γ(W.variety.X, ⊤) G.rank) hb3.1 hb3.2.1 (_root_.Desingularization.FunctorialResolution.FiberPointConstruction.goodSetupSubmodule G) (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.singularLocusIdeal R W) G.reesData q m S T6 hρ F ι Λ Ach ci cj hh J
      k₀ d {G.relativeDimension} (fun _ => 1) hR (_root_.Desingularization.FunctorialResolution.FiberPointConstruction.PolynomialReesData.span_units_eq_of_field _root_.Desingularization.FunctorialResolution.FiberPointConstruction.PolynomialReesData.isUnit_of_ne_zero_monomialFractionField _)
      (_root_.Desingularization.FunctorialResolution.FiberPointConstruction.PolynomialReesData.span_units_eq_of_field _root_.Desingularization.FunctorialResolution.FiberPointConstruction.PolynomialReesData.isUnit_of_ne_zero_monomialFractionField _) (_root_.Desingularization.FunctorialResolution.FiberPointConstruction.isDimensionDecomposition_singleton k G.reesData G.hasRelativeDimension) hFF
      _root_.Desingularization.FunctorialResolution.SncCharts.NormalCrossingsGluing.normalCrossings_of_tubeChartBlowups.{u} hP
      (_root_.Desingularization.FunctorialResolution.SquareRootCharts.ChainNormalCrossings.snc_closure_of_full_piece k Γ(W.variety.X, ⊤) (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField Γ(W.variety.X, ⊤) G.rank) G.reesData q m S T6 hρ F ι Λ Ach ci cj hh J k₀ d hP hFπ hMap)
      ⟨mc, cc, mn, nnG, mJ, JG⟩ c1 c2 c4⟩

end

end Desingularization.FunctorialResolution.LaurentCharts.HomogeneousChainGluing
