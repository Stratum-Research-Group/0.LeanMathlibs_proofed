import Desingularization.FunctorialResolution.ArtinianChainConstruction.ChartAlgebras
import Desingularization.FunctorialResolution.ArtinianChainConstruction.GeneratorConditions
import Desingularization.FunctorialResolution.ChainConstruction.Definitions
import Desingularization.FunctorialResolution.ChartChainConditions
import Desingularization.FunctorialResolution.FiberPointConstruction.ChainData
import Desingularization.FunctorialResolution.GoodSetups.Definitions
import Desingularization.FunctorialResolution.GroupoidQuotient.QuotientConditions
import Desingularization.FunctorialResolution.GroupoidSmoothness.JetPresentation.BigradedDataAndJets
import Desingularization.FunctorialResolution.GroupoidSmoothness.JetPresentation.JetBasisChangeIdeal
import Desingularization.FunctorialResolution.JetCoversAndArcLifts
import Desingularization.FunctorialResolution.JetTubes.JetSetup.Defs
import Desingularization.FunctorialResolution.JetTubes.JetSetup.FormalPoints
import Desingularization.FunctorialResolution.JetTubes.JetSetup.TubeChart.TubeCovers
import Desingularization.FunctorialResolution.LaurentCharts.ArcsToLaurentData
import Desingularization.FunctorialResolution.LaurentCharts.HomogeneousChainConditions
import Desingularization.FunctorialResolution.NormalizedChartConditions
import Desingularization.FunctorialResolution.NormalizedReesAlgebra.Definitions
import Desingularization.FunctorialResolution.VectorExtensionGroup.VectorExtensionGroup
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.NormalizedBlowupModels.ToricLogRegularity
namespace Desingularization.FunctorialResolution.LaurentCharts.HomogeneityConditions
universe u

section

open AlgebraicGeometry CategoryTheory

noncomputable section

def _root_.Desingularization.FunctorialResolution.LaurentCharts.IsHomogeneouslyGenerated {A : Type u} [CommRing A] [IsDomain A] {r : ℕ} (X : Subalgebra A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r)) (T : Set (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r)) : Prop :=
  Submodule.span X T = Submodule.span X {x | x ∈ Submodule.span X T ∧ _root_.Desingularization.FunctorialResolution.LaurentCharts.IsHomogeneousFraction x}

def _root_.Desingularization.FunctorialResolution.LaurentCharts.NormalizedIdealGeneratorsHomogeneous : Prop :=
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
    Submodule.span A {x | x ∈ 𝔈 ∧ _root_.Desingularization.FunctorialResolution.LaurentCharts.IsHomogeneousFraction x} = 𝔈 → _root_.Desingularization.FunctorialResolution.ChainConstruction.IsDimensionDecomposition k Q s e → _root_.Desingularization.FunctorialResolution.ArcsLiftToCharts.{u} →
    _root_.Desingularization.FunctorialResolution.JetCoverConditions S T6 hρ F Ach ci cj hh J k₀ d →
    _root_.Desingularization.FunctorialResolution.GoodSetups.SplitsAlong Q (_root_.Desingularization.FunctorialResolution.GoodSetups.weightSubmodule A r) → S.groupoidIdeal = S.jetData.basisChangeIdeal k → ∀ (wt : Fin S.jetData.rank → Fin r →₀ ℕ), (∀ i, S.jetElements i ∈ _root_.Desingularization.FunctorialResolution.GoodSetups.weightSubmodule A r (wt i)) →
    ∀ (mc : ℕ) (cc : Fin mc → _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r), Submodule.span A (Set.range cc) = 𝔈 * (𝔈 * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal IS) →
    (∀ i, IsUnit (cc i)) → (∀ i, _root_.Desingularization.FunctorialResolution.LaurentCharts.IsHomogeneousFraction (cc i)) →
    ∀ (mn : Fin mc → ℕ) (nnG : ∀ i, Fin (mn i) → _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r), _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.IsCenterGeneratorFamily IS cc nnG → _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.CenterGeneratorsAgreeWithFitting k Q 𝔈 IS s e cc nnG →
      _root_.Desingularization.FunctorialResolution.FiberPointConstruction.CenterGeneratorsMatchFitting k 𝔈 IS Q (fun i => _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.blowupChartAlgebra (A := A) cc (cc i)) (fun i => Set.range (nnG i)) →
      ∀ i, _root_.Desingularization.FunctorialResolution.LaurentCharts.IsHomogeneouslyGenerated (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.blowupChartAlgebra (A := A) cc (cc i)) (Set.range (nnG i))

def _root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousJetGeneratorsExist : Prop :=
  ∀ (k : Type u) [Field k] [PerfectField k] [_root_.Desingularization.PerfectBaseField k] (p : ℕ) [Fact p.Prime] [CharP k p] (A : Type u)
    [CommRing A] [IsDomain A] [Algebra k A] (r : ℕ),
    Algebra.FiniteType k A → IsReduced A → ∀ (𝔈 : Submodule A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r)) (IS : Ideal A) (Q : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.BigradedData A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r)) (q m : ℕ)
    [IsDomain (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.powerSubalgebra k Q.baseIdeal q)] (S : _root_.Desingularization.FunctorialResolution.JetTubes.JetSetup k A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) Q q m) (T6 : S.TubeCover) (hρ : _root_.Desingularization.FunctorialResolution.GroupoidQuotient.IsRepresentation S.ρ)
    (F : _root_.Desingularization.LogRegularModels.TorusInvariantPair k S.AmbientFunctionField (S.jetData.rank + 2)) (ι Λ : Type) [Fintype ι] [Fintype Λ] (Ach : ι → Subalgebra k S.AmbientFunctionField)
    (ci cj : Λ → ι) (hh : Λ → _root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField S.jetData.rank (S.L + S.jetData.rank) S.AmbientFunctionField) (J : _root_.Desingularization.LogRegularModels.IdealSheaf k S.AmbientFunctionField) (k₀ d : ℕ)
    (s : Finset ℕ) (e : ℕ → _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r),
    _root_.Desingularization.FunctorialResolution.GoodSetups.IsReesDatum Q 𝔈 IS →
    Submodule.span A {x | x ∈ 𝔈 ∧ IsUnit x} = 𝔈 →
    Submodule.span A {x | x ∈ 𝔈 * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal IS ∧ IsUnit x} = 𝔈 * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal IS → _root_.Desingularization.FunctorialResolution.ChainConstruction.IsDimensionDecomposition k Q s e → _root_.Desingularization.FunctorialResolution.ArcsLiftToCharts.{u} →
    _root_.Desingularization.FunctorialResolution.JetCoverConditions S T6 hρ F Ach ci cj hh J k₀ d →
    _root_.Desingularization.FunctorialResolution.GoodSetups.SplitsAlong Q (_root_.Desingularization.FunctorialResolution.GoodSetups.weightSubmodule A r) → S.groupoidIdeal = S.jetData.basisChangeIdeal k → ∀ (wt : Fin S.jetData.rank → Fin r →₀ ℕ), (∀ i, S.jetElements i ∈ _root_.Desingularization.FunctorialResolution.GoodSetups.weightSubmodule A r (wt i)) →
    ∀ (mc : ℕ) (cc : Fin mc → _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r), Submodule.span A (Set.range cc) = 𝔈 * (𝔈 * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal IS) →
    (∀ i, IsUnit (cc i)) → (∀ i, _root_.Desingularization.FunctorialResolution.LaurentCharts.IsHomogeneousFraction (cc i)) →
    _root_.Desingularization.FunctorialResolution.NormInvariantUnderGroupoid S Ach J →
    ∀ (mn : Fin mc → ℕ) (nnG : ∀ i, Fin (mn i) → _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r), (∀ i l, _root_.Desingularization.FunctorialResolution.LaurentCharts.IsHomogeneousFraction (nnG i l)) → _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.IsCenterGeneratorFamily IS cc nnG →
      _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.CenterGeneratorsAgreeWithFitting k Q 𝔈 IS s e cc nnG → _root_.Desingularization.FunctorialResolution.FiberPointConstruction.CenterGeneratorsMatchFitting k 𝔈 IS Q (fun i => _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.blowupChartAlgebra (A := A) cc (cc i)) (fun i => Set.range (nnG i)) →
      _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.SecondChartsLocallyCovered k Q 𝔈 IS s e cc nnG →
    ∀ (mJ : ∀ i, Fin (mn i) → ℕ) (JG : ∀ i l, Fin (mJ i l) → _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r), _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.IsJetGeneratorFamily IS cc nnG JG →
      _root_.Desingularization.FunctorialResolution.FiberPointConstruction.JetGeneratorsCutOutBound S Ach J d (⟨mc, cc, mn, nnG, mJ, JG⟩ : _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ChainData A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r)) →
      _root_.Desingularization.FunctorialResolution.GeneratorNormsMatchSections S Ach J d (fun il : (Σ i : Fin mc, Fin (mn i)) => _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.secondBlowupChartAlgebra (A := A) cc nnG il.1 il.2)
        (fun il => Set.range (JG il.1 il.2)) →
      _root_.Desingularization.FunctorialResolution.GeneratorIdealsIntegrallyClosed (fun il : (Σ i : Fin mc, Fin (mn i)) => _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.secondBlowupChartAlgebra (A := A) cc nnG il.1 il.2) (fun il => Set.range (JG il.1 il.2)) →
      ∀ i l, _root_.Desingularization.FunctorialResolution.LaurentCharts.IsHomogeneouslyGenerated (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.secondBlowupChartAlgebra (A := A) cc nnG i l) (Set.range (JG i l))

end

end

end Desingularization.FunctorialResolution.LaurentCharts.HomogeneityConditions
