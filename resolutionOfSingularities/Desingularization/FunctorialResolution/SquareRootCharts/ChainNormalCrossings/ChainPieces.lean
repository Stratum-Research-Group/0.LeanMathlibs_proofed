import Desingularization.FunctorialResolution.ChainConstruction.Definitions
import Desingularization.FunctorialResolution.FiberPointConstruction.ChainData
import Desingularization.FunctorialResolution.GoodSetups.Definitions
import Desingularization.FunctorialResolution.GroupoidQuotient.QuotientConditions
import Desingularization.FunctorialResolution.GroupoidSmoothness.JetPresentation.BigradedDataAndJets
import Desingularization.FunctorialResolution.JetCoversAndArcLifts
import Desingularization.FunctorialResolution.JetTubes.JetSetup.Defs
import Desingularization.FunctorialResolution.JetTubes.JetSetup.FormalPoints
import Desingularization.FunctorialResolution.JetTubes.JetSetup.TubeChart.TubeCovers
import Desingularization.FunctorialResolution.NormalizedReesAlgebra.Definitions
import Desingularization.FunctorialResolution.SncCharts.Definitions
import Desingularization.FunctorialResolution.SncCharts.NormalCrossingsGluing.TubeChartProperties
import Desingularization.FunctorialResolution.VectorExtensionGroup.VectorExtensionGroup
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.NormalizedBlowupModels.ToricLogRegularity
namespace Desingularization.FunctorialResolution.SquareRootCharts.ChainNormalCrossings.ChainPieces
universe u

section

noncomputable section

def _root_.Desingularization.FunctorialResolution.SquareRootCharts.ChainNormalCrossings.HasNormalCrossingsOnChainPieces {A K : Type u} [CommRing A] [CommRing K] [Algebra A K] (IS : Ideal A) (C : _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ChainData A K) : Prop :=
  ∀ i l l' (P : Ideal (C.thirdChartAlgebra i l l')) [P.IsPrime], IS.map (algebraMap A (C.thirdChartAlgebra i l l')) ≤ P →
    _root_.Desingularization.FunctorialResolution.SncCharts.IsSimpleNormalCrossing (Localization.AtPrime P) (IS.map (algebraMap A (Localization.AtPrime P))) Fin.elim0

def _root_.Desingularization.FunctorialResolution.SquareRootCharts.ChainNormalCrossings.ChainPiecesNormalCrossings : Prop :=
  ∀ (k : Type u) [Field k] [PerfectField k] [_root_.Desingularization.PerfectBaseField k] (p : ℕ) [Fact p.Prime] [CharP k p] (A K : Type u)
    [CommRing A] [Algebra k A] [CommRing K] [Algebra A K],
    Algebra.FiniteType k A → IsReduced A → ∀ (𝔈 : Submodule A K) (IS : Ideal A) (Q : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.BigradedData A K) (q m : ℕ)
    [IsDomain (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.powerSubalgebra k Q.baseIdeal q)] (S : _root_.Desingularization.FunctorialResolution.JetTubes.JetSetup k A K Q q m) (T6 : S.TubeCover) (hρ : _root_.Desingularization.FunctorialResolution.GroupoidQuotient.IsRepresentation S.ρ)
    (F : _root_.Desingularization.LogRegularModels.TorusInvariantPair k S.AmbientFunctionField (S.jetData.rank + 2)) (ι Λ : Type) [Fintype ι] [Fintype Λ] (Ach : ι → Subalgebra k S.AmbientFunctionField)
    (ci cj : Λ → ι) (hh : Λ → _root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField S.jetData.rank (S.L + S.jetData.rank) S.AmbientFunctionField) (J : _root_.Desingularization.LogRegularModels.IdealSheaf k S.AmbientFunctionField) (k₀ d : ℕ)
    (s : Finset ℕ) (e : ℕ → K),
    _root_.Desingularization.FunctorialResolution.GoodSetups.IsReesDatum Q 𝔈 IS →
    Submodule.span A {x | x ∈ 𝔈 ∧ IsUnit x} = 𝔈 →
    Submodule.span A {x | x ∈ 𝔈 * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal IS ∧ IsUnit x} = 𝔈 * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal IS →
    _root_.Desingularization.FunctorialResolution.ChainConstruction.IsDimensionDecomposition k Q s e → _root_.Desingularization.FunctorialResolution.ArcsLiftToCharts.{u} → _root_.Desingularization.FunctorialResolution.SncCharts.NormalCrossingsGluing.NormalCrossingsOfTubeChartBlowups.{u} → _root_.Desingularization.FunctorialResolution.JetCoverConditions S T6 hρ F Ach ci cj hh J k₀ d →
    _root_.Desingularization.FunctorialResolution.SncCharts.NormalCrossingsGluing.TubeChartBlowupsHaveNormalCrossings S T6 Ach J k₀ d →
    ∀ C : _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ChainData A K, _root_.Desingularization.FunctorialResolution.FiberPointConstruction.IsCompatibleChain 𝔈 IS C → _root_.Desingularization.FunctorialResolution.FiberPointConstruction.JetGeneratorsCutOutBound S Ach J d C →
      _root_.Desingularization.FunctorialResolution.FiberPointConstruction.CenterGeneratorsMatchFitting k 𝔈 IS Q C.chartAlgebra (fun i => Set.range (C.centerGenerator i)) → _root_.Desingularization.FunctorialResolution.SquareRootCharts.ChainNormalCrossings.HasNormalCrossingsOnChainPieces IS C

end

end

end Desingularization.FunctorialResolution.SquareRootCharts.ChainNormalCrossings.ChainPieces
