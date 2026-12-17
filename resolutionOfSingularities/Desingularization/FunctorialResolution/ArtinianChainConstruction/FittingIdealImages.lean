import Desingularization.FunctorialResolution.ArtinianChainConstruction.ChartAlgebras
import Desingularization.FunctorialResolution.ArtinianChainConstruction.FittingImageCompatibility
import Desingularization.FunctorialResolution.ChainConstruction.Definitions
import Desingularization.FunctorialResolution.FiberPointConstruction.ChainData
import Desingularization.FunctorialResolution.GoodSetups.Definitions
import Desingularization.FunctorialResolution.GroupoidQuotient.QuotientConditions
import Desingularization.FunctorialResolution.GroupoidSmoothness.JetPresentation.BigradedDataAndJets
import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ReesData
import Desingularization.FunctorialResolution.JetCoversAndArcLifts
import Desingularization.FunctorialResolution.JetTubes.JetSetup.Defs
import Desingularization.FunctorialResolution.JetTubes.JetSetup.FormalPoints
import Desingularization.FunctorialResolution.JetTubes.JetSetup.TubeChart.TubeCovers
import Desingularization.FunctorialResolution.NormalizedReesAlgebra.Definitions
import Desingularization.FunctorialResolution.VectorExtensionGroup.VectorExtensionGroup
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.NormalizedBlowupModels.ToricLogRegularity
namespace Desingularization.FunctorialResolution.ArtinianChainConstruction.FittingIdealImages
universe u

section

noncomputable section

def _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.CenterPowerInFittingIdealImage : Prop :=
  ∀ (k : Type u) [Field k] [PerfectField k] [_root_.Desingularization.PerfectBaseField k] (p : ℕ) [Fact p.Prime] [CharP k p] (A K : Type u)
    [CommRing A] [Algebra k A] [CommRing K] [Algebra A K],
    Algebra.FiniteType k A → IsReduced A → ∀ (𝔈 : Submodule A K) (IS : Ideal A) (Q : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.BigradedData A K) (q m : ℕ)
    [IsDomain (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.powerSubalgebra k Q.baseIdeal q)] (S : _root_.Desingularization.FunctorialResolution.JetTubes.JetSetup k A K Q q m) (T6 : S.TubeCover) (hρ : _root_.Desingularization.FunctorialResolution.GroupoidQuotient.IsRepresentation S.ρ)
    (F : _root_.Desingularization.LogRegularModels.TorusInvariantPair k S.AmbientFunctionField (S.jetData.rank + 2)) (ι Λ : Type) [Fintype ι] [Fintype Λ] (Ach : ι → Subalgebra k S.AmbientFunctionField)
    (ci cj : Λ → ι) (hh : Λ → _root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField S.jetData.rank (S.L + S.jetData.rank) S.AmbientFunctionField) (J : _root_.Desingularization.LogRegularModels.IdealSheaf k S.AmbientFunctionField) (k₀ d : ℕ)
    (s : Finset ℕ) (e : ℕ → K),
    _root_.Desingularization.FunctorialResolution.GoodSetups.IsReesDatum Q 𝔈 IS → _root_.Desingularization.FunctorialResolution.ChainConstruction.IsDimensionDecomposition k Q s e → _root_.Desingularization.FunctorialResolution.ArcsLiftToCharts.{u} → _root_.Desingularization.FunctorialResolution.JetCoverConditions S T6 hρ F Ach ci cj hh J k₀ d →
    ∀ (mc : ℕ) (cc : Fin mc → K), Submodule.span A (Set.range cc) = 𝔈 * (𝔈 * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal IS) → (∀ i, IsUnit (cc i)) →
    ∀ (c c' : K) (hc : c ∈ Q.piece (0 + 1, 0)) (hc' : c' ∈ Q.piece (0, 0 + 1)), c ∈ 𝔈 → c' ∈ 𝔈 * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal IS →
      ∀ (hu : IsUnit (c * c')) (ρ : _root_.Desingularization.FunctorialResolution.GoodSetups.normalizedBlowupChartAway (𝔈 * (𝔈 * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal IS)) (c * c') →+* Q.Chart hc hc'),
      _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.IsReesChartEmbedding Q 𝔈 IS c c' hc hc' ρ →
      ∃ h : ℕ, ∀ x ∈ IS ^ h, algebraMap A K x ∈ _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.fittingIdealImage k Q 𝔈 IS s e c c' hc hc' hu ρ

def _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.FittingIdealImageSubsetCenterSpan : Prop :=
  ∀ (k : Type u) [Field k] [PerfectField k] [_root_.Desingularization.PerfectBaseField k] (p : ℕ) [Fact p.Prime] [CharP k p] (A K : Type u)
    [CommRing A] [Algebra k A] [CommRing K] [Algebra A K],
    Algebra.FiniteType k A → IsReduced A → ∀ (𝔈 : Submodule A K) (IS : Ideal A) (Q : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.BigradedData A K) (q m : ℕ)
    [IsDomain (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.powerSubalgebra k Q.baseIdeal q)] (S : _root_.Desingularization.FunctorialResolution.JetTubes.JetSetup k A K Q q m) (T6 : S.TubeCover) (hρ : _root_.Desingularization.FunctorialResolution.GroupoidQuotient.IsRepresentation S.ρ)
    (F : _root_.Desingularization.LogRegularModels.TorusInvariantPair k S.AmbientFunctionField (S.jetData.rank + 2)) (ι Λ : Type) [Fintype ι] [Fintype Λ] (Ach : ι → Subalgebra k S.AmbientFunctionField)
    (ci cj : Λ → ι) (hh : Λ → _root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField S.jetData.rank (S.L + S.jetData.rank) S.AmbientFunctionField) (J : _root_.Desingularization.LogRegularModels.IdealSheaf k S.AmbientFunctionField) (k₀ d : ℕ)
    (s : Finset ℕ) (e : ℕ → K),
    _root_.Desingularization.FunctorialResolution.GoodSetups.IsReesDatum Q 𝔈 IS → _root_.Desingularization.FunctorialResolution.ChainConstruction.IsDimensionDecomposition k Q s e → _root_.Desingularization.FunctorialResolution.ArcsLiftToCharts.{u} → _root_.Desingularization.FunctorialResolution.JetCoverConditions S T6 hρ F Ach ci cj hh J k₀ d →
    ∀ (mc : ℕ) (cc : Fin mc → K), Submodule.span A (Set.range cc) = 𝔈 * (𝔈 * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal IS) → (∀ i, IsUnit (cc i)) →
    ∀ (c c' : K) (hc : c ∈ Q.piece (0 + 1, 0)) (hc' : c' ∈ Q.piece (0, 0 + 1)), c ∈ 𝔈 → c' ∈ 𝔈 * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal IS →
      ∀ (hu : IsUnit (c * c')) (ρ : _root_.Desingularization.FunctorialResolution.GoodSetups.normalizedBlowupChartAway (𝔈 * (𝔈 * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal IS)) (c * c') →+* Q.Chart hc hc'),
      _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.IsReesChartEmbedding Q 𝔈 IS c c' hc hc' ρ →
      _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.fittingIdealImage k Q 𝔈 IS s e c c' hc hc' hu ρ ⊆
        Submodule.span (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.blowupChartAlgebra (A := A) cc (c * c')) (algebraMap A K '' (IS : Set A))

def _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.FittingIdealImageEqCenterSet : Prop :=
  ∀ (k : Type u) [Field k] [PerfectField k] [_root_.Desingularization.PerfectBaseField k] (p : ℕ) [Fact p.Prime] [CharP k p] (A K : Type u)
    [CommRing A] [Algebra k A] [CommRing K] [Algebra A K],
    Algebra.FiniteType k A → IsReduced A → ∀ (𝔈 : Submodule A K) (IS : Ideal A) (Q : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.BigradedData A K) (q m : ℕ)
    [IsDomain (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.powerSubalgebra k Q.baseIdeal q)] (S : _root_.Desingularization.FunctorialResolution.JetTubes.JetSetup k A K Q q m) (T6 : S.TubeCover) (hρ : _root_.Desingularization.FunctorialResolution.GroupoidQuotient.IsRepresentation S.ρ)
    (F : _root_.Desingularization.LogRegularModels.TorusInvariantPair k S.AmbientFunctionField (S.jetData.rank + 2)) (ι Λ : Type) [Fintype ι] [Fintype Λ] (Ach : ι → Subalgebra k S.AmbientFunctionField)
    (ci cj : Λ → ι) (hh : Λ → _root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField S.jetData.rank (S.L + S.jetData.rank) S.AmbientFunctionField) (J : _root_.Desingularization.LogRegularModels.IdealSheaf k S.AmbientFunctionField) (k₀ d : ℕ)
    (s : Finset ℕ) (e : ℕ → K),
    _root_.Desingularization.FunctorialResolution.GoodSetups.IsReesDatum Q 𝔈 IS → _root_.Desingularization.FunctorialResolution.ChainConstruction.IsDimensionDecomposition k Q s e → _root_.Desingularization.FunctorialResolution.ArcsLiftToCharts.{u} → _root_.Desingularization.FunctorialResolution.JetCoverConditions S T6 hρ F Ach ci cj hh J k₀ d →
    ∀ (mc : ℕ) (cc : Fin mc → K), Submodule.span A (Set.range cc) = 𝔈 * (𝔈 * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal IS) → (∀ i, IsUnit (cc i)) →
    ∀ (c c' : K) (hc : c ∈ Q.piece (0 + 1, 0)) (hc' : c' ∈ Q.piece (0, 0 + 1)), c ∈ 𝔈 → c' ∈ 𝔈 * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal IS →
      ∀ (hu : IsUnit (c * c')) (ρ : _root_.Desingularization.FunctorialResolution.GoodSetups.normalizedBlowupChartAway (𝔈 * (𝔈 * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal IS)) (c * c') →+* Q.Chart hc hc'),
      _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.IsReesChartEmbedding Q 𝔈 IS c c' hc hc' ρ →
      _root_.Desingularization.FunctorialResolution.FiberPointConstruction.centerSet k Q c c' hc hc' = _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.fittingIdealImage k Q 𝔈 IS s e c c' hc hc' hu ρ ∧
        _root_.Desingularization.FunctorialResolution.FiberPointConstruction.reesDiagonalSet Q c c' = (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.blowupChartAlgebra (A := A) cc (c * c') : Set K)

def _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.CenterGeneratorsGlue : Prop :=
  ∀ (A K : Type u) [CommRing A] [CommRing K] [Algebra A K] [IsNoetherianRing A] [IsArtinianRing K] [IsReduced K]
    (IS : Ideal A) (mc : ℕ) (cc : Fin mc → K) (Ch : Type u) (bC : Ch → K) (N : Ch → Set K),
    (∀ α, bC α ∈ Submodule.span A (Set.range cc)) → (∀ α, IsUnit (bC α)) →
    (∀ α β, Submodule.span (Algebra.adjoin A ((_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.blowupChartAlgebra (A := A) cc (bC α) : Set K) ∪ (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.blowupChartAlgebra (A := A) cc (bC β) : Set K)))
      (N α) = Submodule.span (Algebra.adjoin A ((_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.blowupChartAlgebra (A := A) cc (bC α) : Set K) ∪ (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.blowupChartAlgebra (A := A) cc (bC β) : Set K)))
      (N β)) →
    (∀ α, N α ⊆ Submodule.span (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.blowupChartAlgebra (A := A) cc (bC α)) (algebraMap A K '' (IS : Set A))) →
    (∀ α, ∃ h : ℕ, ∀ x ∈ IS ^ h, algebraMap A K x ∈ N α) →
    (∀ i, IsUnit (cc i)) → ∀ (r : ℕ) (F : Fin r → Ch), (∀ i, cc i ∈ Submodule.span A (Set.range (bC ∘ F))) →
    (∀ i, IsNoetherianRing (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.blowupChartAlgebra (A := A) cc (cc i))) → (∃ g ∈ IS, IsUnit (algebraMap A K g)) →
    ∃ (mn : Fin mc → ℕ) (nnG : ∀ i, Fin (mn i) → K), _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.IsCenterGeneratorFamily IS cc nnG ∧
      ∀ i α, Submodule.span (Algebra.adjoin A ((_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.blowupChartAlgebra (A := A) cc (cc i) : Set K) ∪ (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.blowupChartAlgebra (A := A) cc (bC α) : Set K)))
          (Set.range (nnG i)) =
        Submodule.span (Algebra.adjoin A ((_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.blowupChartAlgebra (A := A) cc (cc i) : Set K) ∪ (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.blowupChartAlgebra (A := A) cc (bC α) : Set K))) (N α)

end

end

end Desingularization.FunctorialResolution.ArtinianChainConstruction.FittingIdealImages
