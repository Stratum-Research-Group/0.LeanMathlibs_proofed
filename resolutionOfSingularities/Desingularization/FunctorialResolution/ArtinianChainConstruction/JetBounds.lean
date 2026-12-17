import Desingularization.FunctorialResolution.ArtinianChainConstruction.ChartAlgebras
import Desingularization.FunctorialResolution.ArtinianChainConstruction.GeneratorConditions
import Desingularization.FunctorialResolution.ChainConstruction.Definitions
import Desingularization.FunctorialResolution.ChainConstruction.ValuationBoundedSets
import Desingularization.FunctorialResolution.ChartChainConditions
import Desingularization.FunctorialResolution.EquivariantResolution.Defs
import Desingularization.FunctorialResolution.FormalTubes.EtaleCoordinateChart.FamilyData
import Desingularization.FunctorialResolution.GoodSetups.Definitions
import Desingularization.FunctorialResolution.GroupoidQuotient.QuotientConditions
import Desingularization.FunctorialResolution.GroupoidSmoothness.JetPresentation.BigradedDataAndJets
import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ReesData
import Desingularization.FunctorialResolution.JetCoversAndArcLifts
import Desingularization.FunctorialResolution.JetTubes.JetSetup.BlowupChartsAndJetPoints
import Desingularization.FunctorialResolution.JetTubes.JetSetup.Defs
import Desingularization.FunctorialResolution.JetTubes.JetSetup.FormalPoints
import Desingularization.FunctorialResolution.JetTubes.JetSetup.TubeChart.TubeCovers
import Desingularization.FunctorialResolution.NormalizedChartConditions
import Desingularization.FunctorialResolution.NormalizedReesAlgebra.Definitions
import Desingularization.FunctorialResolution.ValuativeIdealBounds.Defs
import Desingularization.FunctorialResolution.ValuativeIdealBounds.EmbeddingRelation
import Desingularization.FunctorialResolution.ValuativeIdealOverlaps.Spans
import Desingularization.FunctorialResolution.VectorExtensionGroup.VectorExtensionGroup
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.NormalizedBlowupModels.ToricLogRegularity
namespace Desingularization.FunctorialResolution.ArtinianChainConstruction.JetBounds
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000

universe u

section

noncomputable section

def _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.JetBoundsAttainedAndCompatible : Prop :=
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
    ∀ (mn : Fin mc → ℕ) (nnG : ∀ i, Fin (mn i) → K), _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.IsCenterGeneratorFamily IS cc nnG → _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.SecondChartsLocallyCovered k Q 𝔈 IS s e cc nnG →
      (∀ (i : Fin mc) (l : Fin (mn i)) (κ : Type u) [Field κ] [Algebra k κ], IsAlgClosed κ →
        ∀ (P : Q.FibrePoint (_root_.Desingularization.FunctorialResolution.FormalTubes.HahnRing κ)) (t : _root_.Desingularization.FunctorialResolution.FormalTubes.HahnRing κ) (P₀ : _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.secondBlowupChartAlgebra (A := A) cc nnG i l →+* _root_.Desingularization.FunctorialResolution.FormalTubes.HahnRing κ), S.IsGoodPoint P t → _root_.Desingularization.FunctorialResolution.PointLiesOver P P₀ →
          ∃ (i₀ : ι) (y : Ach i₀ →ₐ[k] _root_.Desingularization.FunctorialResolution.FormalTubes.HahnRing κ), (∀ v (hv : S.ambientCoordinate v ∈ Ach i₀), y ⟨_, hv⟩ = S.basePointCoordinates P t v) ∧
            ∃ f ∈ _root_.Desingularization.FunctorialResolution.ValuativeIdealBounds.boundedValuationIdeal S Ach J d (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.secondBlowupChartAlgebra (A := A) cc nnG i l), _root_.Desingularization.FunctorialResolution.setNorm y {a : Ach i₀ | (a : S.AmbientFunctionField) ∈ _root_.Desingularization.FunctorialResolution.EquivariantResolution.globalSections J (Ach i₀)} ^ d ≤ _root_.Desingularization.FunctorialResolution.FormalTubes.hahnNorm (P₀ f)) ∧
      ∀ (i : Fin mc) (l : Fin (mn i)) (i' : Fin mc) (l' : Fin (mn i')),
        Submodule.span (Algebra.adjoin A ((_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.secondBlowupChartAlgebra (A := A) cc nnG i l : Set K) ∪ _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.secondBlowupChartAlgebra (A := A) cc nnG i' l')) (Subtype.val '' (_root_.Desingularization.FunctorialResolution.ValuativeIdealBounds.boundedValuationIdeal S Ach J d (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.secondBlowupChartAlgebra (A := A) cc nnG i l) : Set (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.secondBlowupChartAlgebra (A := A) cc nnG i l))) =
          Submodule.span (Algebra.adjoin A ((_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.secondBlowupChartAlgebra (A := A) cc nnG i l : Set K) ∪ _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.secondBlowupChartAlgebra (A := A) cc nnG i' l')) (Subtype.val '' (_root_.Desingularization.FunctorialResolution.ValuativeIdealBounds.boundedValuationIdeal S Ach J d (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.secondBlowupChartAlgebra (A := A) cc nnG i' l') : Set (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.secondBlowupChartAlgebra (A := A) cc nnG i' l')))

def _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.SecondChartsAttainBound : Prop :=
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
    ∀ (mn : Fin mc → ℕ) (nnG : ∀ i, Fin (mn i) → K), _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.IsCenterGeneratorFamily IS cc nnG → _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.SecondChartsLocallyCovered k Q 𝔈 IS s e cc nnG →
      ∀ (i : Fin mc) (l : Fin (mn i)) (κ : Type u) [Field κ] [Algebra k κ], IsAlgClosed κ →
        ∀ (P : Q.FibrePoint (_root_.Desingularization.FunctorialResolution.FormalTubes.HahnRing κ)) (t : _root_.Desingularization.FunctorialResolution.FormalTubes.HahnRing κ) (P₀ : _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.secondBlowupChartAlgebra (A := A) cc nnG i l →+* _root_.Desingularization.FunctorialResolution.FormalTubes.HahnRing κ), S.IsGoodPoint P t → _root_.Desingularization.FunctorialResolution.PointLiesOver P P₀ →
          ∃ (i₀ : ι) (y : Ach i₀ →ₐ[k] _root_.Desingularization.FunctorialResolution.FormalTubes.HahnRing κ), (∀ v (hv : S.ambientCoordinate v ∈ Ach i₀), y ⟨_, hv⟩ = S.basePointCoordinates P t v) ∧
            ∃ f ∈ _root_.Desingularization.FunctorialResolution.ValuativeIdealBounds.boundedValuationIdeal S Ach J d (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.secondBlowupChartAlgebra (A := A) cc nnG i l), _root_.Desingularization.FunctorialResolution.setNorm y {a : Ach i₀ | (a : S.AmbientFunctionField) ∈ _root_.Desingularization.FunctorialResolution.EquivariantResolution.globalSections J (Ach i₀)} ^ d ≤ _root_.Desingularization.FunctorialResolution.FormalTubes.hahnNorm (P₀ f)

def _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.BoundedValuationSetLocalizes : Prop :=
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
    ∀ (mn : Fin mc → ℕ) (nnG : ∀ i, Fin (mn i) → K), _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.IsCenterGeneratorFamily IS cc nnG → _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.SecondChartsLocallyCovered k Q 𝔈 IS s e cc nnG →
      ∀ (i : Fin mc) (l : Fin (mn i)) (x : K), x ∈ _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.secondBlowupChartAlgebra (A := A) cc nnG i l → x ∈ nonZeroDivisors K →
        _root_.Desingularization.FunctorialResolution.ChainConstruction.valuationBoundedSet S Ach J d (_root_.Desingularization.FunctorialResolution.ChainConstruction.adjoinInverse (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.secondBlowupChartAlgebra (A := A) cc nnG i l) x) ⊆
          (Submodule.span (_root_.Desingularization.FunctorialResolution.ChainConstruction.adjoinInverse (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.secondBlowupChartAlgebra (A := A) cc nnG i l) x) (Subtype.val '' (_root_.Desingularization.FunctorialResolution.ValuativeIdealBounds.boundedValuationIdeal S Ach J d (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.secondBlowupChartAlgebra (A := A) cc nnG i l) : Set (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.secondBlowupChartAlgebra (A := A) cc nnG i l))) : Set K)

def _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.SecondChartsAttainBoundLocally : Prop :=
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
    ∀ (mn : Fin mc → ℕ) (nnG : ∀ i, Fin (mn i) → K), _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.IsCenterGeneratorFamily IS cc nnG → _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.SecondChartsLocallyCovered k Q 𝔈 IS s e cc nnG →
      ∀ (i : Fin mc) (l : Fin (mn i)) (κ : Type u) [Field κ] [Algebra k κ], IsAlgClosed κ →
        ∀ (P : Q.FibrePoint (_root_.Desingularization.FunctorialResolution.FormalTubes.HahnRing κ)) (t : _root_.Desingularization.FunctorialResolution.FormalTubes.HahnRing κ) (P₀ : _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.secondBlowupChartAlgebra (A := A) cc nnG i l →+* _root_.Desingularization.FunctorialResolution.FormalTubes.HahnRing κ), S.IsGoodPoint P t → _root_.Desingularization.FunctorialResolution.PointLiesOver P P₀ →
        ∃ (x : K) (hx : x ∈ _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.secondBlowupChartAlgebra (A := A) cc nnG i l), x ∈ nonZeroDivisors K ∧ IsUnit (P₀ ⟨x, hx⟩) ∧
          ∃ g ∈ _root_.Desingularization.FunctorialResolution.ChainConstruction.valuationBoundedSet S Ach J d (_root_.Desingularization.FunctorialResolution.ChainConstruction.adjoinInverse (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.secondBlowupChartAlgebra (A := A) cc nnG i l) x), ∃ (N : ℕ) (hN : x ^ N * g ∈ _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.secondBlowupChartAlgebra (A := A) cc nnG i l),
          ∃ (i₀ : ι) (y : Ach i₀ →ₐ[k] _root_.Desingularization.FunctorialResolution.FormalTubes.HahnRing κ), (∀ v (hv : S.ambientCoordinate v ∈ Ach i₀), y ⟨_, hv⟩ = S.basePointCoordinates P t v) ∧
            _root_.Desingularization.FunctorialResolution.setNorm y {a : Ach i₀ | (a : S.AmbientFunctionField) ∈ _root_.Desingularization.FunctorialResolution.EquivariantResolution.globalSections J (Ach i₀)} ^ d ≤ _root_.Desingularization.FunctorialResolution.FormalTubes.hahnNorm (P₀ ⟨x ^ N * g, hN⟩)

def _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.ArcPointExtendsToLocalization : Prop :=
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
    ∀ (mn : Fin mc → ℕ) (nnG : ∀ i, Fin (mn i) → K), _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.IsCenterGeneratorFamily IS cc nnG → _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.SecondChartsLocallyCovered k Q 𝔈 IS s e cc nnG →
      ∀ (i : Fin mc) (l : Fin (mn i)) (κ : Type u) [Field κ] [Algebra k κ], IsAlgClosed κ →
        ∀ (P : Q.FibrePoint (_root_.Desingularization.FunctorialResolution.FormalTubes.HahnRing κ)) (t : _root_.Desingularization.FunctorialResolution.FormalTubes.HahnRing κ) (P₀ : _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.secondBlowupChartAlgebra (A := A) cc nnG i l →+* _root_.Desingularization.FunctorialResolution.FormalTubes.HahnRing κ), S.IsGoodPoint P t → _root_.Desingularization.FunctorialResolution.PointLiesOver P P₀ →
      ∀ (x : K) (hx : x ∈ _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.secondBlowupChartAlgebra (A := A) cc nnG i l), x ∈ nonZeroDivisors K → IsUnit (P₀ ⟨x, hx⟩) →
        ∃ P₁ : _root_.Desingularization.FunctorialResolution.ChainConstruction.adjoinInverse (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.secondBlowupChartAlgebra (A := A) cc nnG i l) x →+* _root_.Desingularization.FunctorialResolution.FormalTubes.HahnRing κ,
          (∀ z : _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.secondBlowupChartAlgebra (A := A) cc nnG i l,
            P₁ ⟨(z : K), (Algebra.subset_adjoin (Set.mem_union_left _ z.2) : (z : K) ∈ _root_.Desingularization.FunctorialResolution.ChainConstruction.adjoinInverse (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.secondBlowupChartAlgebra (A := A) cc nnG i l) x)⟩ =
              P₀ z) ∧ _root_.Desingularization.FunctorialResolution.PointLiesOver P P₁

def _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.ChartAlgebraAttainsBound : Prop :=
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
      _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.IsReesChartEmbedding Q 𝔈 IS c c' hc hc' ρ → ∀ g ∈ Ideal.comap ρ (_root_.Desingularization.FunctorialResolution.ChainConstruction.weightedFittingIdeal k Q hc hc' s e),
        _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.awayToFractions (c * c') hu (g : Localization.Away (c * c')) ∈ nonZeroDivisors K →
      ∀ (κ : Type u) [Field κ] [Algebra k κ], IsAlgClosed κ →
        ∀ (P : Q.FibrePoint (_root_.Desingularization.FunctorialResolution.FormalTubes.HahnRing κ)) (t : _root_.Desingularization.FunctorialResolution.FormalTubes.HahnRing κ) (P₀ : _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.localizedChartAlgebra k Q 𝔈 IS s e cc c c' hc hc' hu ρ g →+* _root_.Desingularization.FunctorialResolution.FormalTubes.HahnRing κ), S.IsGoodPoint P t → _root_.Desingularization.FunctorialResolution.PointLiesOver P P₀ →
        ∃ (i₀ : ι) (y : Ach i₀ →ₐ[k] _root_.Desingularization.FunctorialResolution.FormalTubes.HahnRing κ), (∀ v (hv : S.ambientCoordinate v ∈ Ach i₀), y ⟨_, hv⟩ = S.basePointCoordinates P t v) ∧
          ∃ h : _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.localizedChartAlgebra k Q 𝔈 IS s e cc c c' hc hc' hu ρ g, (h : K) ∈ _root_.Desingularization.FunctorialResolution.ChainConstruction.valuationBoundedSet S Ach J d (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.localizedChartAlgebra k Q 𝔈 IS s e cc c c' hc hc' hu ρ g) ∧ _root_.Desingularization.FunctorialResolution.setNorm y {a : Ach i₀ | (a : S.AmbientFunctionField) ∈ _root_.Desingularization.FunctorialResolution.EquivariantResolution.globalSections J (Ach i₀)} ^ d ≤ _root_.Desingularization.FunctorialResolution.FormalTubes.hahnNorm (P₀ h)

def _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.LiftAndDescentBound : Prop :=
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
      _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.IsReesChartEmbedding Q 𝔈 IS c c' hc hc' ρ → ∀ g ∈ Ideal.comap ρ (_root_.Desingularization.FunctorialResolution.ChainConstruction.weightedFittingIdeal k Q hc hc' s e),
        _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.awayToFractions (c * c') hu (g : Localization.Away (c * c')) ∈ nonZeroDivisors K →
        letI : Algebra k (Q.Chart hc hc') := _root_.Desingularization.FunctorialResolution.JetTubes.JetSetup.chartAlgebra hc hc'
        letI : Algebra k (_root_.Desingularization.FunctorialResolution.normalizedBlowupChart (_root_.Desingularization.FunctorialResolution.ChainConstruction.weightedFittingIdeal k Q hc hc' s e) (ρ g)) :=
          ((algebraMap (Q.Chart hc hc') (_root_.Desingularization.FunctorialResolution.normalizedBlowupChart (_root_.Desingularization.FunctorialResolution.ChainConstruction.weightedFittingIdeal k Q hc hc' s e) (ρ g))).comp (algebraMap k (Q.Chart hc hc'))).toAlgebra
        let toR : Q.bigradedAlgebra →+* _root_.Desingularization.FunctorialResolution.normalizedBlowupChart (_root_.Desingularization.FunctorialResolution.ChainConstruction.weightedFittingIdeal k Q hc hc' s e) (ρ g) :=
          (algebraMap (Q.Chart hc hc') (_root_.Desingularization.FunctorialResolution.normalizedBlowupChart (_root_.Desingularization.FunctorialResolution.ChainConstruction.weightedFittingIdeal k Q hc hc' s e) (ρ g))).comp (algebraMap Q.bigradedAlgebra (Q.Chart hc hc'))
        let Tch : _root_.Desingularization.FunctorialResolution.normalizedBlowupChart (_root_.Desingularization.FunctorialResolution.ChainConstruction.weightedFittingIdeal k Q hc hc' s e) (ρ g) := algebraMap (Q.Chart hc hc') (_root_.Desingularization.FunctorialResolution.normalizedBlowupChart (_root_.Desingularization.FunctorialResolution.ChainConstruction.weightedFittingIdeal k Q hc hc' s e) (ρ g)) (Q.chartParameter hc hc')
      ∀ (κ : Type u) [Field κ] [Algebra k κ], IsAlgClosed κ →
        ∀ (P : Q.FibrePoint (_root_.Desingularization.FunctorialResolution.FormalTubes.HahnRing κ)) (t : _root_.Desingularization.FunctorialResolution.FormalTubes.HahnRing κ) (P₀ : _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.localizedChartAlgebra k Q 𝔈 IS s e cc c c' hc hc' hu ρ g →+* _root_.Desingularization.FunctorialResolution.FormalTubes.HahnRing κ), S.IsGoodPoint P t → _root_.Desingularization.FunctorialResolution.PointLiesOver P P₀ →
        ∃ η : _root_.Desingularization.FunctorialResolution.normalizedBlowupChart (_root_.Desingularization.FunctorialResolution.ChainConstruction.weightedFittingIdeal k Q hc hc' s e) (ρ g) →ₐ[k] _root_.Desingularization.FunctorialResolution.FormalTubes.HahnRing κ, (∀ x, P.eval x = η (toR x)) ∧
          ∃ G : Finset (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.localizedChartAlgebra k Q 𝔈 IS s e cc c c' hc hc' hu ρ g), (∀ h ∈ G, (h : K) ∈ _root_.Desingularization.FunctorialResolution.ChainConstruction.valuationBoundedSet S Ach J d (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.localizedChartAlgebra k Q 𝔈 IS s e cc c c' hc hc' hu ρ g)) ∧
            ∀ φ ∈ _root_.Desingularization.FunctorialResolution.jetIdealSet S Ach J d toR Tch, ∃ h ∈ G, _root_.Desingularization.FunctorialResolution.FormalTubes.hahnNorm (η φ) ≤ _root_.Desingularization.FunctorialResolution.FormalTubes.hahnNorm (P₀ h)

def _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.ArcLiftsToCharts : Prop :=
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
      _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.IsReesChartEmbedding Q 𝔈 IS c c' hc hc' ρ → ∀ g ∈ Ideal.comap ρ (_root_.Desingularization.FunctorialResolution.ChainConstruction.weightedFittingIdeal k Q hc hc' s e),
        _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.awayToFractions (c * c') hu (g : Localization.Away (c * c')) ∈ nonZeroDivisors K →
        letI : Algebra k (Q.Chart hc hc') := _root_.Desingularization.FunctorialResolution.JetTubes.JetSetup.chartAlgebra hc hc'
        letI : Algebra k (_root_.Desingularization.FunctorialResolution.normalizedBlowupChart (_root_.Desingularization.FunctorialResolution.ChainConstruction.weightedFittingIdeal k Q hc hc' s e) (ρ g)) :=
          ((algebraMap (Q.Chart hc hc') (_root_.Desingularization.FunctorialResolution.normalizedBlowupChart (_root_.Desingularization.FunctorialResolution.ChainConstruction.weightedFittingIdeal k Q hc hc' s e) (ρ g))).comp (algebraMap k (Q.Chart hc hc'))).toAlgebra
        let toR : Q.bigradedAlgebra →+* _root_.Desingularization.FunctorialResolution.normalizedBlowupChart (_root_.Desingularization.FunctorialResolution.ChainConstruction.weightedFittingIdeal k Q hc hc' s e) (ρ g) :=
          (algebraMap (Q.Chart hc hc') (_root_.Desingularization.FunctorialResolution.normalizedBlowupChart (_root_.Desingularization.FunctorialResolution.ChainConstruction.weightedFittingIdeal k Q hc hc' s e) (ρ g))).comp (algebraMap Q.bigradedAlgebra (Q.Chart hc hc'))
        let Tch : _root_.Desingularization.FunctorialResolution.normalizedBlowupChart (_root_.Desingularization.FunctorialResolution.ChainConstruction.weightedFittingIdeal k Q hc hc' s e) (ρ g) := algebraMap (Q.Chart hc hc') (_root_.Desingularization.FunctorialResolution.normalizedBlowupChart (_root_.Desingularization.FunctorialResolution.ChainConstruction.weightedFittingIdeal k Q hc hc' s e) (ρ g)) (Q.chartParameter hc hc')
      ∀ (κ : Type u) [Field κ] [Algebra k κ], IsAlgClosed κ →
        ∀ (P : Q.FibrePoint (_root_.Desingularization.FunctorialResolution.FormalTubes.HahnRing κ)) (t : _root_.Desingularization.FunctorialResolution.FormalTubes.HahnRing κ) (P₀ : _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.localizedChartAlgebra k Q 𝔈 IS s e cc c c' hc hc' hu ρ g →+* _root_.Desingularization.FunctorialResolution.FormalTubes.HahnRing κ), S.IsGoodPoint P t → _root_.Desingularization.FunctorialResolution.PointLiesOver P P₀ →
        ∃ η : _root_.Desingularization.FunctorialResolution.normalizedBlowupChart (_root_.Desingularization.FunctorialResolution.ChainConstruction.weightedFittingIdeal k Q hc hc' s e) (ρ g) →ₐ[k] _root_.Desingularization.FunctorialResolution.FormalTubes.HahnRing κ, ∀ x, P.eval x = η (toR x)

def _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.JetIdealDescendsToChartAlgebra : Prop :=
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
      _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.IsReesChartEmbedding Q 𝔈 IS c c' hc hc' ρ → ∀ g ∈ Ideal.comap ρ (_root_.Desingularization.FunctorialResolution.ChainConstruction.weightedFittingIdeal k Q hc hc' s e),
        _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.awayToFractions (c * c') hu (g : Localization.Away (c * c')) ∈ nonZeroDivisors K →
        letI : Algebra k (Q.Chart hc hc') := _root_.Desingularization.FunctorialResolution.JetTubes.JetSetup.chartAlgebra hc hc'
        letI : Algebra k (_root_.Desingularization.FunctorialResolution.normalizedBlowupChart (_root_.Desingularization.FunctorialResolution.ChainConstruction.weightedFittingIdeal k Q hc hc' s e) (ρ g)) :=
          ((algebraMap (Q.Chart hc hc') (_root_.Desingularization.FunctorialResolution.normalizedBlowupChart (_root_.Desingularization.FunctorialResolution.ChainConstruction.weightedFittingIdeal k Q hc hc' s e) (ρ g))).comp (algebraMap k (Q.Chart hc hc'))).toAlgebra
        let toR : Q.bigradedAlgebra →+* _root_.Desingularization.FunctorialResolution.normalizedBlowupChart (_root_.Desingularization.FunctorialResolution.ChainConstruction.weightedFittingIdeal k Q hc hc' s e) (ρ g) :=
          (algebraMap (Q.Chart hc hc') (_root_.Desingularization.FunctorialResolution.normalizedBlowupChart (_root_.Desingularization.FunctorialResolution.ChainConstruction.weightedFittingIdeal k Q hc hc' s e) (ρ g))).comp (algebraMap Q.bigradedAlgebra (Q.Chart hc hc'))
        let Tch : _root_.Desingularization.FunctorialResolution.normalizedBlowupChart (_root_.Desingularization.FunctorialResolution.ChainConstruction.weightedFittingIdeal k Q hc hc' s e) (ρ g) := algebraMap (Q.Chart hc hc') (_root_.Desingularization.FunctorialResolution.normalizedBlowupChart (_root_.Desingularization.FunctorialResolution.ChainConstruction.weightedFittingIdeal k Q hc hc' s e) (ρ g)) (Q.chartParameter hc hc')
      ∃ G : Finset (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.localizedChartAlgebra k Q 𝔈 IS s e cc c c' hc hc' hu ρ g), (∀ h ∈ G, (h : K) ∈ _root_.Desingularization.FunctorialResolution.ChainConstruction.valuationBoundedSet S Ach J d (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.localizedChartAlgebra k Q 𝔈 IS s e cc c c' hc hc' hu ρ g)) ∧
        ∀ φ ∈ _root_.Desingularization.FunctorialResolution.jetIdealSet S Ach J d toR Tch, φ ∈ Ideal.span {r : _root_.Desingularization.FunctorialResolution.normalizedBlowupChart (_root_.Desingularization.FunctorialResolution.ChainConstruction.weightedFittingIdeal k Q hc hc' s e) (ρ g) | ∃ h ∈ G, _root_.Desingularization.FunctorialResolution.ValuativeIdealBounds.EmbeddingRelation toR (h : K) r}

def _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.BoundedValuationSpansAgreeOnOverlaps : Prop :=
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
    ∀ (mn : Fin mc → ℕ) (nnG : ∀ i, Fin (mn i) → K), _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.IsCenterGeneratorFamily IS cc nnG → _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.SecondChartsLocallyCovered k Q 𝔈 IS s e cc nnG →
      ∀ (i : Fin mc) (l : Fin (mn i)) (i' : Fin mc) (l' : Fin (mn i')),
        Submodule.span (Algebra.adjoin A ((_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.secondBlowupChartAlgebra (A := A) cc nnG i l : Set K) ∪ _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.secondBlowupChartAlgebra (A := A) cc nnG i' l')) (Subtype.val '' (_root_.Desingularization.FunctorialResolution.ValuativeIdealBounds.boundedValuationIdeal S Ach J d (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.secondBlowupChartAlgebra (A := A) cc nnG i l) : Set (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.secondBlowupChartAlgebra (A := A) cc nnG i l))) =
          Submodule.span (Algebra.adjoin A ((_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.secondBlowupChartAlgebra (A := A) cc nnG i l : Set K) ∪ _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.secondBlowupChartAlgebra (A := A) cc nnG i' l')) (Subtype.val '' (_root_.Desingularization.FunctorialResolution.ValuativeIdealBounds.boundedValuationIdeal S Ach J d (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.secondBlowupChartAlgebra (A := A) cc nnG i' l') : Set (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.secondBlowupChartAlgebra (A := A) cc nnG i' l')))

def _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.BoundedValuationSetLocalizesOnOverlaps : Prop :=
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
    ∀ (mn : Fin mc → ℕ) (nnG : ∀ i, Fin (mn i) → K), _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.IsCenterGeneratorFamily IS cc nnG → _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.SecondChartsLocallyCovered k Q 𝔈 IS s e cc nnG →
      ∀ (i : Fin mc) (l : Fin (mn i)) (h : K) (_ : h ∈ _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.secondBlowupChartAlgebra (A := A) cc nnG i l), h ∈ nonZeroDivisors K →
        ∀ f ∈ _root_.Desingularization.FunctorialResolution.ValuativeIdealBounds.boundedValuationIdeal S Ach J d (_root_.Desingularization.FunctorialResolution.ChainConstruction.adjoinInverse (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.secondBlowupChartAlgebra (A := A) cc nnG i l) h),
          (f : K) ∈ Submodule.span (_root_.Desingularization.FunctorialResolution.ChainConstruction.adjoinInverse (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.secondBlowupChartAlgebra (A := A) cc nnG i l) h) (Subtype.val '' (_root_.Desingularization.FunctorialResolution.ValuativeIdealBounds.boundedValuationIdeal S Ach J d (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.secondBlowupChartAlgebra (A := A) cc nnG i l) : Set (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.secondBlowupChartAlgebra (A := A) cc nnG i l)))

def _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.SecondChartOverlapIsLocalization : Prop :=
  ∀ (A K : Type u) [CommRing A] [CommRing K] [Algebra A K] [IsArtinianRing K] (IS : Ideal A)
    (mc : ℕ) (cc : Fin mc → K), (∀ i, IsUnit (cc i)) → ∀ (mn : Fin mc → ℕ) (nnG : ∀ i, Fin (mn i) → K),
    _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.IsCenterGeneratorFamily IS cc nnG → ∀ (i : Fin mc) (l : Fin (mn i)) (i' : Fin mc) (l' : Fin (mn i')),
      ∃ h ∈ _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.secondBlowupChartAlgebra (A := A) cc nnG i l, h ∈ nonZeroDivisors K ∧ Algebra.adjoin A ((_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.secondBlowupChartAlgebra (A := A) cc nnG i l : Set K) ∪ _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.secondBlowupChartAlgebra (A := A) cc nnG i' l') = _root_.Desingularization.FunctorialResolution.ChainConstruction.adjoinInverse (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.secondBlowupChartAlgebra (A := A) cc nnG i l) h

end

end

end Desingularization.FunctorialResolution.ArtinianChainConstruction.JetBounds
