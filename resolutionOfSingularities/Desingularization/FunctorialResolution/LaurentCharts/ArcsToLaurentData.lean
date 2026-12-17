import Desingularization.FunctorialResolution.FiberPointConstruction.CanonicalChains
import Desingularization.FunctorialResolution.FiberPointConstruction.ChainData
import Desingularization.FunctorialResolution.GoodSetups.Definitions
import Desingularization.FunctorialResolution.GradedLaurentCharts.ChainData
import Desingularization.FunctorialResolution.GradedLaurentCharts.ChartChains
import Desingularization.FunctorialResolution.GradedLaurentCharts.DegreeZeroParts
import Desingularization.FunctorialResolution.GradedLaurentCharts.IteratedInversionData
import Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebraGradings
import Desingularization.FunctorialResolution.LaurentCharts.Definitions
import Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.MonomialFractionField
import Desingularization.FunctorialResolution.NormalizedReesAlgebra.Definitions
import Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule.PrincipalizationInputs
import Desingularization.FunctorialResolution.SncCharts.GradedCentres.GradedCentre
import Desingularization.FunctorialResolution.SquareRootCharts.ChainNormalCrossings.ChainPieces
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
namespace Desingularization.FunctorialResolution.LaurentCharts.ArcsToLaurentData
universe u

section

open AlgebraicGeometry

section

variable {A : Type u} [CommRing A] [IsDomain A] {r : ℕ}

def _root_.Desingularization.FunctorialResolution.LaurentCharts.IsHomogeneousFraction (x : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) : Prop :=
  ∃ (n : Fin r → ℤ) (c : FractionRing A), c ≠ 0 ∧ x = _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r (AddMonoidAlgebra.single n c)

def _root_.Desingularization.FunctorialResolution.LaurentCharts.IsHomogeneousChain (C : _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ChainData A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r)) : Prop :=
  (∀ i, _root_.Desingularization.FunctorialResolution.LaurentCharts.IsHomogeneousFraction (C.chartGenerator i)) ∧ (∀ i l, _root_.Desingularization.FunctorialResolution.LaurentCharts.IsHomogeneousFraction (C.centerGenerator i l)) ∧ ∀ i l l', _root_.Desingularization.FunctorialResolution.LaurentCharts.IsHomogeneousFraction (C.jetGenerator i l l')

def _root_.Desingularization.FunctorialResolution.LaurentCharts.laurentIntegralPart (X : Subalgebra A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r)) (τ : Fin r → FractionRing A) : Set (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) :=
  {y | IsIntegral (Algebra.adjoin A ((X : Set (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r)) ∪
    Set.range (fun D => _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.weightTwoMonomial D (τ D))) ∪
    Set.range (fun D => _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r (AddMonoidAlgebra.single (-(2 • Pi.single D 1)) (τ D)⁻¹)))) y}

def _root_.Desingularization.FunctorialResolution.LaurentCharts.ChainLinksToLaurentSubalgebra (C : _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ChainData A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r)) {k : Type u} [Field k] [Algebra k (FractionRing A)]
    (Rg : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)) (τ : Fin r → FractionRing A) : Prop :=
  ∃ (i : Fin C.chartCount) (l : Fin (C.centerCount i)) (l' : Fin (C.jetCount i l)) (g : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r), _root_.Desingularization.FunctorialResolution.LaurentCharts.IsHomogeneousFraction g ∧ g ∈ C.thirdChartAlgebra i l l' ∧
    _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r '' (Rg : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)) =
      _root_.Desingularization.FunctorialResolution.LaurentCharts.laurentIntegralPart (Algebra.adjoin A ((C.thirdChartAlgebra i l l' : Set (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r)) ∪ {g⁻¹})) τ ∧
    ∀ D, _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r (AddMonoidAlgebra.single (-(2 • Pi.single D 1)) (τ D)⁻¹) ∈
      Algebra.adjoin A ((C.thirdChartAlgebra i l l' : Set (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r)) ∪ {g⁻¹})

end

section

variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] {r : ℕ}

def _root_.Desingularization.FunctorialResolution.LaurentCharts.IsLaurentChartInvariant (R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) (cπ : K) (nπ : Fin r → ℤ) (τ : Fin r → K) : Prop :=
  _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsGradedSubalgebra R ∧ IsNoetherianRing R ∧ Algebra.FiniteType k R ∧ cπ ≠ 0 ∧ AddMonoidAlgebra.single nπ cπ ∈ R ∧
    _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.IsSncGradedChart R (AddMonoidAlgebra.single nπ cπ) (Fin.elim0 : Fin 0 → _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∧
    (∀ D, τ D ≠ 0 ∧ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.weightTwoMonomial D (τ D) ∈ R ∧ AddMonoidAlgebra.single (-(2 • Pi.single D 1)) (τ D)⁻¹ ∈ R ∧ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.coordinate D ∈ R) ∧
    _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HasParityFactorization R cπ nπ Finset.univ

end

def _root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousChainExists : Prop :=
  ∀ (k : Type u) [Field k] [PerfectField k] (p : ℕ) [Fact p.Prime] [CharP k p] (s j : ℕ) (R : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule k s j)
    (W : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s) (w : W.variety.X) (G : _root_.Desingularization.FunctorialResolution.GoodSetups.GoodSetup R W w),
    letI := G.isDomain
    ∃ C : _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ChainData Γ(W.variety.X, ⊤) (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField Γ(W.variety.X, ⊤) G.rank),
      _root_.Desingularization.FunctorialResolution.FiberPointConstruction.IsRegularChain G.baseIdeal (_root_.Desingularization.FunctorialResolution.FiberPointConstruction.goodSetupSubmodule G) (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.singularLocusIdeal R W) C ∧ _root_.Desingularization.FunctorialResolution.FiberPointConstruction.IsPrincipalOnCharts G.baseIdeal C ∧ _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ChainIsCanonical R W w C ∧ _root_.Desingularization.FunctorialResolution.LaurentCharts.IsHomogeneousChain C ∧
      _root_.Desingularization.FunctorialResolution.SquareRootCharts.ChainNormalCrossings.HasNormalCrossingsOnChainPieces (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.singularLocusIdeal R W) C

attribute [local instance] _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.algebraFunctionField

section

variable {k : Type u} [Field k]

def _root_.Desingularization.FunctorialResolution.LaurentCharts.LaurentDataAt {s j : ℕ} (R : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule k s j) (W : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s) (w : W.variety.X) (G : _root_.Desingularization.FunctorialResolution.GoodSetups.GoodSetup R W w)
    (CI : ∀ C : Subalgebra Γ(W.variety.X, ⊤) (FractionRing Γ(W.variety.X, ⊤)), ℕ → Ideal C)
    (C : @_root_.Desingularization.FunctorialResolution.FiberPointConstruction.ChainData Γ(W.variety.X, ⊤) (@_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField Γ(W.variety.X, ⊤) _ G.rank)) : Prop :=
  letI := G.isDomain
  ∃ (n : ℕ) (mc : ℕ → ℕ) (gens : ℕ → ℕ → List (FractionRing Γ(W.variety.X, ⊤))) (par : ℕ → ℕ → ℕ × ℕ)
      (Rg : ℕ → Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing Γ(W.variety.X, ⊤)) G.rank))
      (cπ : ℕ → FractionRing Γ(W.variety.X, ⊤)) (nπ : ℕ → Fin G.rank → ℤ) (τ : ℕ → Fin G.rank → FractionRing Γ(W.variety.X, ⊤)),
    _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.GradedChartSkeletonAt R W G.isAffine w G.baseIdeal CI n mc gens par G.rank G.componentIndex Rg 1
      (fun i _ => {AddMonoidAlgebra.single (nπ i) (cπ i)}) cπ nπ τ ∧
    ∀ i < mc n,
      (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.degreeZeroPart (Rg i) : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing Γ(W.variety.X, ⊤)) G.rank)) =
        (fun x => AddMonoidAlgebra.single 0 x) '' (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.normalizedBlowupChain Γ(W.variety.X, ⊤) gens par n i : Set (FractionRing Γ(W.variety.X, ⊤))) ∧
      _root_.Desingularization.FunctorialResolution.LaurentCharts.IsLaurentChartInvariant (Rg i) (cπ i) (nπ i) (τ i) ∧ _root_.Desingularization.FunctorialResolution.LaurentCharts.ChainLinksToLaurentSubalgebra C (Rg i) (τ i) ∧
      (∃ hπ : AddMonoidAlgebra.single (nπ i) (cπ i) ∈ Rg i, Ideal.span {(⟨_, hπ⟩ : Rg i)} =
        (Ideal.span {x : Rg i | ∃ a ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.singularLocusIdeal R W, (x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing Γ(W.variety.X, ⊤)) G.rank) =
          AddMonoidAlgebra.single 0 (algebraMap Γ(W.variety.X, ⊤) (FractionRing Γ(W.variety.X, ⊤)) a)}).radical) ∧
      (∀ (Q : Ideal (Rg i)) [Q.IsPrime], _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneousIdeal (Rg i) Q →
        ∀ hπ : AddMonoidAlgebra.single (nπ i) (cπ i) ∈ Rg i, (⟨_, hπ⟩ : Rg i) ∉ Q →
          IsRegularLocalRing (Localization.AtPrime Q))

end

def _root_.Desingularization.FunctorialResolution.LaurentCharts.ArcsToLaurentData (CI : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ColumnIdealFamily.{u}) : Prop :=
  ∀ (k : Type u) [Field k] [PerfectField k] (p : ℕ) [Fact p.Prime] [CharP k p] (s j : ℕ) (R : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule k s j)
    (W : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s) (w : W.variety.X) (G : _root_.Desingularization.FunctorialResolution.GoodSetups.GoodSetup R W w),
    letI := G.isDomain
    ∀ C : _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ChainData Γ(W.variety.X, ⊤) (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField Γ(W.variety.X, ⊤) G.rank),
      _root_.Desingularization.FunctorialResolution.FiberPointConstruction.IsRegularChain G.baseIdeal (_root_.Desingularization.FunctorialResolution.FiberPointConstruction.goodSetupSubmodule G) (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.singularLocusIdeal R W) C → _root_.Desingularization.FunctorialResolution.FiberPointConstruction.IsPrincipalOnCharts G.baseIdeal C → _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ChainIsCanonical R W w C → _root_.Desingularization.FunctorialResolution.LaurentCharts.IsHomogeneousChain C →
      _root_.Desingularization.FunctorialResolution.SquareRootCharts.ChainNormalCrossings.HasNormalCrossingsOnChainPieces (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.singularLocusIdeal R W) C →
      _root_.Desingularization.FunctorialResolution.LaurentCharts.LaurentDataAt R W w G (CI k s j R W) C

def _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightDataOfLaurentData (CI : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ColumnIdealFamily.{u}) : Prop :=
  ∀ (k : Type u) [Field k] [PerfectField k] (p : ℕ) [Fact p.Prime] [CharP k p] (s j : ℕ) (R : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule k s j)
    (W : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s) (w : W.variety.X) (G : _root_.Desingularization.FunctorialResolution.GoodSetups.GoodSetup R W w),
    letI := G.isDomain
    ∀ C : _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ChainData Γ(W.variety.X, ⊤) (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField Γ(W.variety.X, ⊤) G.rank),
      _root_.Desingularization.FunctorialResolution.LaurentCharts.LaurentDataAt R W w G (CI k s j R W) C → _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.GradedChartDataAt R W G.isAffine w G.baseIdeal (CI k s j R W)

def _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightDataOfChains (CI : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ColumnIdealFamily.{u}) : Prop :=
  _root_.Desingularization.FunctorialResolution.GoodSetups.GoodSetupExistsNearGeneralPoint.{u} → _root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousChainExists.{u} → _root_.Desingularization.FunctorialResolution.LaurentCharts.ArcsToLaurentData CI → _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightDataOfLaurentData CI → _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ExistsGradedChartDataEverywhere CI

end

end Desingularization.FunctorialResolution.LaurentCharts.ArcsToLaurentData
