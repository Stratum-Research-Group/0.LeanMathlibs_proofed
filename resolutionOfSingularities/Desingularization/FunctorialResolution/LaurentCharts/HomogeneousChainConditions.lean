import Desingularization.FunctorialResolution.ChainConstruction.Definitions
import Desingularization.FunctorialResolution.ChartChainConditions
import Desingularization.FunctorialResolution.FiberPointConstruction.CanonicalChains
import Desingularization.FunctorialResolution.FiberPointConstruction.ChainData
import Desingularization.FunctorialResolution.FormalTubes.TubeChartConditions
import Desingularization.FunctorialResolution.GoodSetups.Definitions
import Desingularization.FunctorialResolution.GradedLaurentCharts.ChartChains
import Desingularization.FunctorialResolution.GroupoidQuotient.QuotientConditions
import Desingularization.FunctorialResolution.GroupoidSmoothness.JetPresentation.BigradedDataAndJets
import Desingularization.FunctorialResolution.GroupoidSmoothness.JetPresentation.JetBasisChangeIdeal
import Desingularization.FunctorialResolution.JetCoversAndArcLifts
import Desingularization.FunctorialResolution.JetTubes.JetSetup.Defs
import Desingularization.FunctorialResolution.JetTubes.JetSetup.FormalPoints
import Desingularization.FunctorialResolution.JetTubes.JetSetup.TubeChart.TubeCovers
import Desingularization.FunctorialResolution.LaurentCharts.ArcsToLaurentData
import Desingularization.FunctorialResolution.NormalizedChartConditions
import Desingularization.FunctorialResolution.NormalizedReesAlgebra.Definitions
import Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule.PrincipalizationInputs
import Desingularization.FunctorialResolution.SquareRootCharts.ChainNormalCrossings.ChainPieces
import Desingularization.FunctorialResolution.VectorExtensionGroup.VectorExtensionGroup
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
import Desingularization.NormalizedBlowupModels.ToricLogRegularity
namespace Desingularization.FunctorialResolution.LaurentCharts.HomogeneousChainConditions
universe u

section

open AlgebraicGeometry CategoryTheory

noncomputable section

attribute [local instance] _root_.Desingularization.FunctorialResolution.GoodSetups.globalSectionsAlgebra

def _root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousChainRegularAndPrincipal : Prop :=
  ∀ (k : Type u) [Field k] [PerfectField k] (p : ℕ) [Fact p.Prime] [CharP k p] (s j : ℕ) (R : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule k s j)
    (W : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s) (w : W.variety.X) (G : _root_.Desingularization.FunctorialResolution.GoodSetups.GoodSetup R W w),
    letI := G.isDomain
    Algebra.FiniteType k Γ(W.variety.X, ⊤) ∧ IsReduced Γ(W.variety.X, ⊤) ∧
    ∃ (mc : ℕ) (cc : Fin mc → _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField Γ(W.variety.X, ⊤) G.rank),
      Submodule.span Γ(W.variety.X, ⊤) (Set.range cc) = (_root_.Desingularization.FunctorialResolution.FiberPointConstruction.goodSetupSubmodule G) * ((_root_.Desingularization.FunctorialResolution.FiberPointConstruction.goodSetupSubmodule G) * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.singularLocusIdeal R W)) ∧ (∀ i, IsUnit (cc i)) ∧
      (∀ i, _root_.Desingularization.FunctorialResolution.LaurentCharts.IsHomogeneousFraction (cc i)) ∧
      ∀ (mn : Fin mc → ℕ) (nnG : ∀ i, Fin (mn i) → _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField Γ(W.variety.X, ⊤) G.rank) (mJ : ∀ i, Fin (mn i) → ℕ)
        (JG : ∀ i l, Fin (mJ i l) → _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField Γ(W.variety.X, ⊤) G.rank),
        _root_.Desingularization.FunctorialResolution.FiberPointConstruction.IsCompatibleChain (_root_.Desingularization.FunctorialResolution.FiberPointConstruction.goodSetupSubmodule G) (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.singularLocusIdeal R W) (⟨mc, cc, mn, nnG, mJ, JG⟩ : _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ChainData _ _) →
        _root_.Desingularization.FunctorialResolution.FiberPointConstruction.IsRegularOverCenter (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.singularLocusIdeal R W) (⟨mc, cc, mn, nnG, mJ, JG⟩ : _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ChainData _ _) →
        _root_.Desingularization.FunctorialResolution.FiberPointConstruction.IsRegularChain G.baseIdeal (_root_.Desingularization.FunctorialResolution.FiberPointConstruction.goodSetupSubmodule G) (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.singularLocusIdeal R W) (⟨mc, cc, mn, nnG, mJ, JG⟩ : _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ChainData _ _) ∧
        _root_.Desingularization.FunctorialResolution.FiberPointConstruction.IsPrincipalOnCharts G.baseIdeal (⟨mc, cc, mn, nnG, mJ, JG⟩ : _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ChainData _ _)

def _root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousCenterAndJetGeneratorsExist : Prop :=
  ∀ (k : Type u) [Field k] [PerfectField k] [_root_.Desingularization.PerfectBaseField k] (p : ℕ) [Fact p.Prime] [CharP k p] (A : Type u)
    [CommRing A] [IsDomain A] [Algebra k A] (r : ℕ),
    Algebra.FiniteType k A → IsReduced A → ∀ (𝔈 : Submodule A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r)) (IS : Ideal A) (Q : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.BigradedData A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r)) (q m : ℕ)
    [IsDomain (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.powerSubalgebra k Q.baseIdeal q)] (S : _root_.Desingularization.FunctorialResolution.JetTubes.JetSetup k A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) Q q m) (T6 : S.TubeCover) (hρ : _root_.Desingularization.FunctorialResolution.GroupoidQuotient.IsRepresentation S.ρ)
    (F : _root_.Desingularization.LogRegularModels.TorusInvariantPair k S.AmbientFunctionField (S.jetData.rank + 2)) (ι Λ : Type) [Fintype ι] [Fintype Λ] (Ach : ι → Subalgebra k S.AmbientFunctionField)
    (ci cj : Λ → ι) (hh : Λ → _root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField S.jetData.rank (S.L + S.jetData.rank) S.AmbientFunctionField) (J : _root_.Desingularization.LogRegularModels.IdealSheaf k S.AmbientFunctionField) (k₀ d : ℕ)
    (s : Finset ℕ) (e : ℕ → _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r),
    _root_.Desingularization.FunctorialResolution.GoodSetups.IsReesDatum Q 𝔈 IS →
    Submodule.span A {x | x ∈ 𝔈 ∧ IsUnit x} = 𝔈 →
    Submodule.span A {x | x ∈ 𝔈 * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal IS ∧ IsUnit x} = 𝔈 * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal IS →
    Submodule.span A {x | x ∈ 𝔈 ∧ _root_.Desingularization.FunctorialResolution.LaurentCharts.IsHomogeneousFraction x} = 𝔈 →
    _root_.Desingularization.FunctorialResolution.ChainConstruction.IsDimensionDecomposition k Q s e → _root_.Desingularization.FunctorialResolution.ArcsLiftToCharts.{u} → _root_.Desingularization.FunctorialResolution.JetCoverConditions S T6 hρ F Ach ci cj hh J k₀ d →
    _root_.Desingularization.FunctorialResolution.GoodSetups.SplitsAlong Q (_root_.Desingularization.FunctorialResolution.GoodSetups.weightSubmodule A r) → S.groupoidIdeal = S.jetData.basisChangeIdeal k → ∀ (wt : Fin S.jetData.rank → Fin r →₀ ℕ), (∀ i, S.jetElements i ∈ _root_.Desingularization.FunctorialResolution.GoodSetups.weightSubmodule A r (wt i)) →
    ∀ (mc : ℕ) (cc : Fin mc → _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r), Submodule.span A (Set.range cc) = 𝔈 * (𝔈 * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal IS) →
    (∀ i, IsUnit (cc i)) → (∀ i, _root_.Desingularization.FunctorialResolution.LaurentCharts.IsHomogeneousFraction (cc i)) →
    ∃ (mn : Fin mc → ℕ) (nnG : ∀ i, Fin (mn i) → _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) (mJ : ∀ i, Fin (mn i) → ℕ)
      (JG : ∀ i l, Fin (mJ i l) → _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r),
      _root_.Desingularization.FunctorialResolution.FiberPointConstruction.IsCompatibleChain 𝔈 IS (⟨mc, cc, mn, nnG, mJ, JG⟩ : _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ChainData A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r)) ∧
      _root_.Desingularization.FunctorialResolution.FiberPointConstruction.JetGeneratorsCutOutBound S Ach J d (⟨mc, cc, mn, nnG, mJ, JG⟩ : _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ChainData A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r)) ∧
      _root_.Desingularization.FunctorialResolution.FiberPointConstruction.IsRegularOverCenter IS (⟨mc, cc, mn, nnG, mJ, JG⟩ : _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ChainData A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r)) ∧
      _root_.Desingularization.FunctorialResolution.FiberPointConstruction.CenterGeneratorsMatchFitting k 𝔈 IS Q (_root_.Desingularization.FunctorialResolution.FiberPointConstruction.ChainData.chartAlgebra (⟨mc, cc, mn, nnG, mJ, JG⟩ : _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ChainData A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r))) (fun i => Set.range (nnG i)) ∧
      _root_.Desingularization.FunctorialResolution.GeneratorNormsMatchSections S Ach J d
        (fun il : (Σ i : Fin mc, Fin (mn i)) => _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ChainData.secondChartAlgebra (⟨mc, cc, mn, nnG, mJ, JG⟩ : _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ChainData A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r)) il.1 il.2)
        (fun il => Set.range (JG il.1 il.2)) ∧
      _root_.Desingularization.FunctorialResolution.GeneratorIdealsIntegrallyClosed
        (fun il : (Σ i : Fin mc, Fin (mn i)) => _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ChainData.secondChartAlgebra (⟨mc, cc, mn, nnG, mJ, JG⟩ : _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ChainData A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r)) il.1 il.2)
        (fun il => Set.range (JG il.1 il.2)) ∧
      (∀ i l, _root_.Desingularization.FunctorialResolution.LaurentCharts.IsHomogeneousFraction (nnG i l)) ∧ ∀ i l l', _root_.Desingularization.FunctorialResolution.LaurentCharts.IsHomogeneousFraction (JG i l l')

def _root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousChainExistsOfParts : Prop :=
  _root_.Desingularization.FunctorialResolution.FullTubeOfPrincipalCharts.{u} → _root_.Desingularization.FunctorialResolution.JetCoverExists.{u} → _root_.Desingularization.FunctorialResolution.ArcsLiftToCharts.{u} → _root_.Desingularization.FunctorialResolution.JetCoverNormInvariant.{u} → _root_.Desingularization.FunctorialResolution.FormalTubes.TubeChartIdealOfLift.{u} → _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ReesChartBoundaryPrincipal.{u} →
    _root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousCenterAndJetGeneratorsExist.{u} → _root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousChainRegularAndPrincipal.{u} → _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ChainCanonicalOfBounds.{u} → _root_.Desingularization.FunctorialResolution.GoodSetups.PolynomialReesDataSplitsByWeight.{u} → _root_.Desingularization.FunctorialResolution.SquareRootCharts.ChainNormalCrossings.ChainPiecesNormalCrossings.{u} → _root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousChainExists.{u}

end

end

end Desingularization.FunctorialResolution.LaurentCharts.HomogeneousChainConditions
