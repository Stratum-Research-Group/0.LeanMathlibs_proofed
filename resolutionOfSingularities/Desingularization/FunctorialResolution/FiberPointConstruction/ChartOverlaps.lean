import Desingularization.FunctorialResolution.FiberPointConstruction.ChainData
import Desingularization.FunctorialResolution.FormalTubes.ArcConditions
import Desingularization.FunctorialResolution.GoodSetups.Definitions
import Desingularization.FunctorialResolution.GroupoidSmoothness.JetPresentation.BigradedDataAndJets
import Desingularization.FunctorialResolution.NormalizedChartConditions
namespace Desingularization.FunctorialResolution.FiberPointConstruction.ChartOverlaps
universe u

section

noncomputable section

def _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ChartOverlapsNormal : Prop :=
  ∀ (k : Type u) [Field k] [PerfectField k] (A K : Type u) [CommRing A] [Algebra k A] [CommRing K] [Algebra A K]
    [Algebra.FiniteType k A] [IsReduced A] (Q : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.BigradedData A K) (𝔈 : Submodule A K) (𝔞 IS : Ideal A), _root_.Desingularization.FunctorialResolution.GoodSetups.IsReesDatum Q 𝔈 IS →
    ∀ C : _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ChainData A K, _root_.Desingularization.FunctorialResolution.FiberPointConstruction.IsRegularChain 𝔞 𝔈 IS C →
    _root_.Desingularization.FunctorialResolution.GeneratorIdealsIntegrallyClosed (fun i : (Σ i, Fin (C.centerCount i)) => C.secondChartAlgebra i.1 i.2) (fun i => Set.range (C.jetGenerator i.1 i.2)) →
    ∀ (B KB : Type u) [CommRing B] [Algebra k B] [Algebra.FiniteType k B] [IsReduced B] [CommRing KB] [Algebra B KB]
      (P : _root_.Desingularization.FunctorialResolution.FiberPointConstruction.SmoothPair k A K Q 𝔞 IS B KB) (𝔈B : Submodule B KB), _root_.Desingularization.FunctorialResolution.GoodSetups.IsReesDatum P.baseData 𝔈B (IS.map P.firstMap) →
      ∀ (i : Fin C.chartCount) (l : Fin (C.centerCount i)) (i' : Fin C.chartCount) (l' : Fin (C.centerCount i')),
      Submodule.span (Algebra.adjoin B ((P.firstFractionMap '' (C.chartAlgebra i : Set K)) ∪ P.secondFractionMap '' (C.chartAlgebra i' : Set K)))
          (P.firstFractionMap '' Set.range (C.centerGenerator i)) =
        Submodule.span (Algebra.adjoin B ((P.firstFractionMap '' (C.chartAlgebra i : Set K)) ∪ P.secondFractionMap '' (C.chartAlgebra i' : Set K)))
          (P.secondFractionMap '' Set.range (C.centerGenerator i')) →
      let Dv := Algebra.adjoin B ((P.firstFractionMap '' (C.secondChartAlgebra i l : Set K)) ∪ P.secondFractionMap '' (C.secondChartAlgebra i' l' : Set K))
      (∀ z : KB, IsIntegral Dv z → z ∈ Dv) ∧ IsNoetherianRing Dv ∧
        (letI : Algebra k Dv := ((algebraMap B Dv).comp (algebraMap k B)).toAlgebra; Algebra.FiniteType k Dv) ∧
        IsIntegrallyClosed Dv ∧
        _root_.Desingularization.FunctorialResolution.FormalTubes.integralClosureOfIdeal (Ideal.span {z : Dv | (z : KB) ∈ P.firstFractionMap '' Set.range (C.jetGenerator i l)}) =
          (Ideal.span {z : Dv | (z : KB) ∈ P.firstFractionMap '' Set.range (C.jetGenerator i l)} : Set Dv) ∧
        _root_.Desingularization.FunctorialResolution.FormalTubes.integralClosureOfIdeal (Ideal.span {z : Dv | (z : KB) ∈ P.secondFractionMap '' Set.range (C.jetGenerator i' l')}) =
          (Ideal.span {z : Dv | (z : KB) ∈ P.secondFractionMap '' Set.range (C.jetGenerator i' l')} : Set Dv)

end

end

end Desingularization.FunctorialResolution.FiberPointConstruction.ChartOverlaps
