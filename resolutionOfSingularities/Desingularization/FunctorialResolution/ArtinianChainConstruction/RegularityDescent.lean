import Desingularization.FunctorialResolution.ArtinianChainConstruction.ChartAlgebras
import Desingularization.FunctorialResolution.ArtinianChainConstruction.GeneratorConditions
import Desingularization.FunctorialResolution.ChainConstruction.Definitions
import Desingularization.FunctorialResolution.ChainConstruction.ValuationBoundedSets
import Desingularization.FunctorialResolution.FiberPointConstruction.ChainData
import Desingularization.FunctorialResolution.GoodSetups.Definitions
import Desingularization.FunctorialResolution.GroupoidQuotient.QuotientConditions
import Desingularization.FunctorialResolution.GroupoidSmoothness.JetPresentation.BigradedDataAndJets
import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ReesData
import Desingularization.FunctorialResolution.IntegralClosureOfBlowupAlgebra
import Desingularization.FunctorialResolution.JetCoversAndArcLifts
import Desingularization.FunctorialResolution.JetTubes.JetSetup.Defs
import Desingularization.FunctorialResolution.JetTubes.JetSetup.FormalPoints
import Desingularization.FunctorialResolution.JetTubes.JetSetup.TubeChart.TubeCovers
import Desingularization.FunctorialResolution.NormalizedReesAlgebra.Definitions
import Desingularization.FunctorialResolution.VectorExtensionGroup.VectorExtensionGroup
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.NormalizedBlowupModels.ToricLogRegularity
namespace Desingularization.FunctorialResolution.ArtinianChainConstruction.RegularityDescent
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000

universe u

section

noncomputable section

theorem _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.mem_span_jetGenerator_iff {k A K : Type u} [Field k] [CommRing A] [Algebra k A] [CommRing K] [Algebra A K] {Q : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.BigradedData A K}
    {q m : ℕ} [IsDomain (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.powerSubalgebra k Q.baseIdeal q)] (S : _root_.Desingularization.FunctorialResolution.JetTubes.JetSetup k A K Q q m) {ι : Type} (Ach : ι → Subalgebra k S.AmbientFunctionField)
    (J : _root_.Desingularization.LogRegularModels.IdealSheaf k S.AmbientFunctionField) (d : ℕ) (C : _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ChainData A K) (h : _root_.Desingularization.FunctorialResolution.FiberPointConstruction.JetGeneratorsCutOutBound S Ach J d C) (i : Fin C.chartCount)
    (l : Fin (C.centerCount i)) (f : K) (hf : f ∈ C.secondChartAlgebra i l) :
    f ∈ Submodule.span (C.secondChartAlgebra i l) (Set.range (C.jetGenerator i l)) ↔ f ∈ _root_.Desingularization.FunctorialResolution.ChainConstruction.valuationBoundedSet S Ach J d (C.secondChartAlgebra i l) := by
  refine (h i l f hf).trans ?_
  constructor
  · intro H
    exact ⟨hf, H⟩
  · intro H
    exact H.elim fun _ H' => H'

def _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.RegularityDescendsToLocalizedCharts : Prop :=
  ∀ (k : Type u) [Field k] [PerfectField k] [_root_.Desingularization.PerfectBaseField k] (p : ℕ) [Fact p.Prime] [CharP k p] (A K : Type u)
    [CommRing A] [Algebra k A] [CommRing K] [Algebra A K],
    Algebra.FiniteType k A → IsReduced A → ∀ (𝔈 : Submodule A K) (IS : Ideal A) (Q : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.BigradedData A K) (q m : ℕ)
    [IsDomain (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.powerSubalgebra k Q.baseIdeal q)] (S : _root_.Desingularization.FunctorialResolution.JetTubes.JetSetup k A K Q q m) (T6 : S.TubeCover) (hρ : _root_.Desingularization.FunctorialResolution.GroupoidQuotient.IsRepresentation S.ρ)
    (F : _root_.Desingularization.LogRegularModels.TorusInvariantPair k S.AmbientFunctionField (S.jetData.rank + 2)) (ι Λ : Type) [Fintype ι] [Fintype Λ] (Ach : ι → Subalgebra k S.AmbientFunctionField)
    (ci cj : Λ → ι) (hh : Λ → _root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField S.jetData.rank (S.L + S.jetData.rank) S.AmbientFunctionField) (J : _root_.Desingularization.LogRegularModels.IdealSheaf k S.AmbientFunctionField) (k₀ d : ℕ)
    (s : Finset ℕ) (e : ℕ → K),
    _root_.Desingularization.FunctorialResolution.GoodSetups.IsReesDatum Q 𝔈 IS →
    Submodule.span A {x | x ∈ 𝔈 ∧ IsUnit x} = 𝔈 →
    Submodule.span A {x | x ∈ 𝔈 * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal IS ∧ IsUnit x} = 𝔈 * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal IS → _root_.Desingularization.FunctorialResolution.ChainConstruction.IsDimensionDecomposition k Q s e → _root_.Desingularization.FunctorialResolution.ArcsLiftToCharts.{u} → _root_.Desingularization.FunctorialResolution.JetCoverConditions S T6 hρ F Ach ci cj hh J k₀ d →
    ∀ (mc : ℕ) (cc : Fin mc → K), Submodule.span A (Set.range cc) = 𝔈 * (𝔈 * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal IS) → (∀ i, IsUnit (cc i)) →
    ∀ (c c' : K) (hc : c ∈ Q.piece (0 + 1, 0)) (hc' : c' ∈ Q.piece (0, 0 + 1)), c ∈ 𝔈 → c' ∈ 𝔈 * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal IS →
      ∀ (hu : IsUnit (c * c')) (ρ : _root_.Desingularization.FunctorialResolution.GoodSetups.normalizedBlowupChartAway (𝔈 * (𝔈 * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal IS)) (c * c') →+* Q.Chart hc hc'),
      _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.IsReesChartEmbedding Q 𝔈 IS c c' hc hc' ρ →
      ∀ g ∈ Ideal.comap ρ (_root_.Desingularization.FunctorialResolution.ChainConstruction.weightedFittingIdeal k Q hc hc' s e),
        _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.awayToFractions (c * c') hu (g : Localization.Away (c * c')) ∈ nonZeroDivisors K →
        ∀ x ∈ _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.localizedChartAlgebra k Q 𝔈 IS s e cc c c' hc hc' hu ρ g, x ∈ nonZeroDivisors K →
          _root_.Desingularization.FunctorialResolution.ChainConstruction.valuationBoundedSet S Ach J d (_root_.Desingularization.FunctorialResolution.ChainConstruction.adjoinInverse (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.localizedChartAlgebra k Q 𝔈 IS s e cc c c' hc hc' hu ρ g) x) =
            (Submodule.span (_root_.Desingularization.FunctorialResolution.ChainConstruction.adjoinInverse (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.localizedChartAlgebra k Q 𝔈 IS s e cc c c' hc hc' hu ρ g) x)
              (_root_.Desingularization.FunctorialResolution.ChainConstruction.valuationBoundedSet S Ach J d (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.localizedChartAlgebra k Q 𝔈 IS s e cc c c' hc hc' hu ρ g)) : Set K) ∧
          ∀ j ∈ Submodule.span (_root_.Desingularization.FunctorialResolution.ChainConstruction.adjoinInverse (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.localizedChartAlgebra k Q 𝔈 IS s e cc c c' hc hc' hu ρ g) x)
              (_root_.Desingularization.FunctorialResolution.ChainConstruction.valuationBoundedSet S Ach J d (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.localizedChartAlgebra k Q 𝔈 IS s e cc c c' hc hc' hu ρ g)), j ∈ nonZeroDivisors K →
            ∀ (Pp : Ideal (_root_.Desingularization.FunctorialResolution.integralClosureOfBlowupAlgebra (A := A) (_root_.Desingularization.FunctorialResolution.ChainConstruction.adjoinInverse (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.localizedChartAlgebra k Q 𝔈 IS s e cc c c' hc hc' hu ρ g) x)
                (_root_.Desingularization.FunctorialResolution.ChainConstruction.valuationBoundedSet S Ach J d (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.localizedChartAlgebra k Q 𝔈 IS s e cc c c' hc hc' hu ρ g)) j)) [Pp.IsPrime],
              IS.map (algebraMap A _) ≤ Pp → IsRegularLocalRing (Localization.AtPrime Pp)

def _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.ValuationBoundedSetEqJetSpan : Prop :=
  ∀ (k : Type u) [Field k] [PerfectField k] [_root_.Desingularization.PerfectBaseField k] (p : ℕ) [Fact p.Prime] [CharP k p] (A K : Type u)
    [CommRing A] [Algebra k A] [CommRing K] [Algebra A K],
    Algebra.FiniteType k A → IsReduced A → ∀ (𝔈 : Submodule A K) (IS : Ideal A) (Q : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.BigradedData A K) (q m : ℕ)
    [IsDomain (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.powerSubalgebra k Q.baseIdeal q)] (S : _root_.Desingularization.FunctorialResolution.JetTubes.JetSetup k A K Q q m) (T6 : S.TubeCover) (hρ : _root_.Desingularization.FunctorialResolution.GroupoidQuotient.IsRepresentation S.ρ)
    (F : _root_.Desingularization.LogRegularModels.TorusInvariantPair k S.AmbientFunctionField (S.jetData.rank + 2)) (ι Λ : Type) [Fintype ι] [Fintype Λ] (Ach : ι → Subalgebra k S.AmbientFunctionField)
    (ci cj : Λ → ι) (hh : Λ → _root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField S.jetData.rank (S.L + S.jetData.rank) S.AmbientFunctionField) (J : _root_.Desingularization.LogRegularModels.IdealSheaf k S.AmbientFunctionField) (k₀ d : ℕ)
    (s : Finset ℕ) (e : ℕ → K),
    _root_.Desingularization.FunctorialResolution.GoodSetups.IsReesDatum Q 𝔈 IS →
    Submodule.span A {x | x ∈ 𝔈 ∧ IsUnit x} = 𝔈 →
    Submodule.span A {x | x ∈ 𝔈 * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal IS ∧ IsUnit x} = 𝔈 * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal IS → _root_.Desingularization.FunctorialResolution.ChainConstruction.IsDimensionDecomposition k Q s e → _root_.Desingularization.FunctorialResolution.ArcsLiftToCharts.{u} → _root_.Desingularization.FunctorialResolution.JetCoverConditions S T6 hρ F Ach ci cj hh J k₀ d →
    ∀ (mc : ℕ) (cc : Fin mc → K), Submodule.span A (Set.range cc) = 𝔈 * (𝔈 * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal IS) → (∀ i, IsUnit (cc i)) →
    ∀ (mn : Fin mc → ℕ) (nnG : ∀ i, Fin (mn i) → K) (mJ : ∀ i, Fin (mn i) → ℕ) (JG : ∀ i l, Fin (mJ i l) → K),
      _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.IsCenterGeneratorFamily IS cc nnG → _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.SecondChartsLocallyCovered k Q 𝔈 IS s e cc nnG →
      (∀ i l l', JG i l l' ∈ _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.secondBlowupChartAlgebra (A := A) cc nnG i l ∧ JG i l l' ∈ nonZeroDivisors K) →
      _root_.Desingularization.FunctorialResolution.FiberPointConstruction.JetGeneratorsCutOutBound S Ach J d (⟨mc, cc, mn, nnG, mJ, JG⟩ : _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ChainData A K) →
      ∀ i l, ∀ x ∈ _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.secondBlowupChartAlgebra (A := A) cc nnG i l, x ∈ nonZeroDivisors K →
        _root_.Desingularization.FunctorialResolution.ChainConstruction.valuationBoundedSet S Ach J d (_root_.Desingularization.FunctorialResolution.ChainConstruction.adjoinInverse (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.secondBlowupChartAlgebra (A := A) cc nnG i l) x) =
          (Submodule.span (_root_.Desingularization.FunctorialResolution.ChainConstruction.adjoinInverse (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.secondBlowupChartAlgebra (A := A) cc nnG i l) x) (Set.range (JG i l)) : Set K)

end

end

end Desingularization.FunctorialResolution.ArtinianChainConstruction.RegularityDescent
