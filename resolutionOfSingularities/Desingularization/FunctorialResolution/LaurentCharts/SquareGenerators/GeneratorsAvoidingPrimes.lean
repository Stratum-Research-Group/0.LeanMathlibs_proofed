import Desingularization.FunctorialResolution.FiberPointConstruction.ChainData
import Desingularization.FunctorialResolution.GoodSetups.Definitions
import Desingularization.FunctorialResolution.GradedLaurentCharts.ChainData
import Desingularization.FunctorialResolution.GradedLaurentCharts.ChartChains
import Desingularization.FunctorialResolution.GradedLaurentCharts.DegreeZeroParts
import Desingularization.FunctorialResolution.GradedLaurentCharts.IteratedInversionData
import Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebraGradings
import Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.AdjoinInverse
import Desingularization.FunctorialResolution.LaurentCharts.ArcsToLaurentData
import Desingularization.FunctorialResolution.LaurentCharts.ChainSettings
import Desingularization.FunctorialResolution.LaurentCharts.ChartConstruction.ChartConstruction
import Desingularization.FunctorialResolution.LaurentCharts.Definitions
import Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.MonomialFractionField
import Desingularization.FunctorialResolution.LaurentCharts.GradedCharts.FiniteGeneration
import Desingularization.FunctorialResolution.LaurentCharts.GradedCharts.GradedSubalgebras
import Desingularization.FunctorialResolution.LaurentCharts.SquareGenerators.DegreeZeroSquares
import Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.DegreeZeroCharts
import Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.GeneratorProducts
import Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.HomogeneousUnits.HomogeneousUnits
import Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.PairwiseProducts
import Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.RadicalLocalization.RadicalLocalization
import Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.UniformizerUnits
import Desingularization.FunctorialResolution.LocalCanonicalChains
import Desingularization.FunctorialResolution.NormalizedReesAlgebra.Definitions
import Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule.PrincipalizationInputs
import Desingularization.FunctorialResolution.SquareRootCharts.ChainNormalCrossings.ChainPieces
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
namespace Desingularization.FunctorialResolution.LaurentCharts.SquareGenerators.GeneratorsAvoidingPrimes
universe u

section

open AlgebraicGeometry AddMonoidAlgebra

section

variable {A : Type u} [CommRing A] [IsDomain A] {r : ℕ} {k : Type u} [Field k] [Algebra k (FractionRing A)]

set_option maxHeartbeats 800000 in
def _root_.Desingularization.FunctorialResolution.LaurentCharts.SquareGenerators.generatorsAvoidingPrimes [PerfectField k] (C : _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ChainData A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r)) (Sj : Ideal A) (hSnc : _root_.Desingularization.FunctorialResolution.SquareRootCharts.ChainNormalCrossings.HasNormalCrossingsOnChainPieces Sj C)
    (hSj : Sj ≠ ⊥) (S : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)) (hSgr : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsGradedSubalgebra S) (hSfg : S.FG)
    (hSfrac : _root_.Desingularization.FunctorialResolution.LaurentCharts.GradedCharts.IsLaurentFractionSubalgebra S) (hAS : ∀ a : A, single 0 (algebraMap A (FractionRing A) a) ∈ S)
    (C3 : Subalgebra A (FractionRing A))
    (hC3 : (fun x => single 0 x) '' (C3 : Set (FractionRing A)) = (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.degreeZeroPart S : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)))
    (hk : ∀ c : k, algebraMap k (FractionRing A) c ∈ C3)
    (τ : Fin r → FractionRing A) (hτ : ∀ D, τ D ≠ 0)
    (hτS : ∀ D, single (2 • Pi.single D 1) (τ D) ∈ S ∧ single (-(2 • Pi.single D 1)) (τ D)⁻¹ ∈ S)
    (i : Fin C.chartCount) (l' : Fin (C.centerCount i)) (g0 : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) (hg0 : _root_.Desingularization.FunctorialResolution.LaurentCharts.IsHomogeneousFraction g0) (hg0m : g0 ∈ C.secondChartAlgebra i l')
    (hS : _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r '' (S : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)) =
      _root_.Desingularization.FunctorialResolution.LaurentCharts.laurentIntegralPart (Algebra.adjoin A ((C.secondChartAlgebra i l' : Set (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r)) ∪ {g0⁻¹})) τ)
    (ht : ∀ D, _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r (single (-(2 • Pi.single D 1)) (τ D)⁻¹) ∈
      Algebra.adjoin A ((C.secondChartAlgebra i l' : Set (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r)) ∪ {g0⁻¹}))
    (w : Fin (C.jetCount i l') → Fin r → ℤ) (c : Fin (C.jetCount i l') → FractionRing A) (hc : ∀ a, c a ≠ 0)
    (hxS : ∀ a, _root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.homogeneousGenerators w c a ∈ S) (hxι : ∀ a, _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r (_root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.homogeneousGenerators w c a) = C.jetGenerator i l' a)
    (L : List (FractionRing A)) (hL1 : ∀ a, _root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.squareCoeff τ (c a) (w a) ∈ L)
    (hL2 : ∀ z ∈ L, single 0 z ∈ Submodule.span S (_root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.generatorProducts w c)) (a0 : Fin (C.jetCount i l')) :
    ∀ (q : Ideal (_root_.Desingularization.FunctorialResolution.normalizedBlowupSubalgebra (C3 : Set (FractionRing A)) {z | z ∈ L} (_root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.squareCoeff τ (c a0) (w a0)))) [q.IsPrime],
      ∃ h : _root_.Desingularization.FunctorialResolution.normalizedBlowupSubalgebra (C3 : Set (FractionRing A)) {z | z ∈ L} (_root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.squareCoeff τ (c a0) (w a0)), h ∉ q ∧
        ((h : FractionRing A) ≠ 0 ∧ ∃ (cπ : FractionRing A) (nπ : Fin r → ℤ), cπ ≠ 0 ∧
          single nπ cπ ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedGradedBlowup S (_root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.generatorProducts w c) (c a0 ^ 2) (2 • w a0) ∧
          ∃ hπ : single nπ cπ ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.piInverted (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedGradedBlowup S (_root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.generatorProducts w c) (c a0 ^ 2) (2 • w a0)) (h : FractionRing A) 0,
            Ideal.span {(⟨_, hπ⟩ : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.piInverted (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedGradedBlowup S (_root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.generatorProducts w c) (c a0 ^ 2) (2 • w a0)) (h : FractionRing A) 0)} =
              _root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.extendedRadical (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.piInverted (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedGradedBlowup S (_root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.generatorProducts w c) (c a0 ^ 2) (2 • w a0)) (h : FractionRing A) 0) Sj) := by
  intro q _
  have hWgr : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsGradedSubalgebra (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedGradedBlowup S (_root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.generatorProducts w c) (c a0 ^ 2) (2 • w a0)) :=
    _root_.Desingularization.FunctorialResolution.LaurentCharts.GradedCharts.normalizedGradedBlowup_isGradedSubalgebra S hSgr _ (_root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.isHomEl_of_mem_pairwiseProducts w c) _ _
  have hWfg : (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedGradedBlowup S (_root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.generatorProducts w c) (c a0 ^ 2) (2 • w a0)).FG :=
    _root_.Desingularization.FunctorialResolution.LaurentCharts.GradedCharts.normalizedGradedBlowup_fg S hSfg hSfrac _ (_root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.pairwiseProducts_finite w c) (c a0 ^ 2) (2 • w a0)
  have hWN : IsNoetherianRing (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedGradedBlowup S (_root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.generatorProducts w c) (c a0 ^ 2) (2 • w a0)) := by
    have : Algebra.FiniteType k (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedGradedBlowup S (_root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.generatorProducts w c) (c a0 ^ 2) (2 • w a0)) := (Subalgebra.fg_iff_finiteType _).1 hWfg
    exact Algebra.FiniteType.isNoetherianRing k _
  have hSW : S ≤ _root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedGradedBlowup S (_root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.generatorProducts w c) (c a0 ^ 2) (2 • w a0) := _root_.Desingularization.FunctorialResolution.LaurentCharts.GradedCharts.le_normalizedGradedBlowup S (_root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.generatorProducts w c) (c a0 ^ 2) (2 • w a0)
  have hτW : ∀ D, single (2 • Pi.single D 1) (τ D) ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedGradedBlowup S (_root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.generatorProducts w c) (c a0 ^ 2) (2 • w a0) ∧
      single (-(2 • Pi.single D 1)) (τ D)⁻¹ ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedGradedBlowup S (_root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.generatorProducts w c) (c a0 ^ 2) (2 • w a0) :=
    fun D => ⟨hSW (hτS D).1, hSW (hτS D).2⟩
  have hAW : ∀ a : A, single 0 (algebraMap A (FractionRing A) a) ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedGradedBlowup S (_root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.generatorProducts w c) (c a0 ^ 2) (2 • w a0) :=
    fun a => hSW (hAS a)
  have h1W : (single 0 (1 : FractionRing A) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r) ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedGradedBlowup S (_root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.generatorProducts w c) (c a0 ^ 2) (2 • w a0) := by
    rw [← AddMonoidAlgebra.one_def]; exact Subalgebra.one_mem _
  have hPL1 : _root_.Desingularization.FunctorialResolution.LaurentCharts.ChainLinksToLaurentSubalgebra C (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedGradedBlowup S (_root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.generatorProducts w c) (c a0 ^ 2) (2 • w a0)) τ :=
    _root_.Desingularization.FunctorialResolution.LaurentCharts.SquareGenerators.prop_of_eq (P := fun W => _root_.Desingularization.FunctorialResolution.LaurentCharts.ChainLinksToLaurentSubalgebra C W τ) (_root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.offZ_one _)
      (_root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.pipeLink_localization C S τ hτ i l' g0 hg0 hg0m hS ht w c hc hxS hxι a0 1 one_ne_zero h1W)
  have hloc := _root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.radical_localization C Sj hSnc _ τ hτ hPL1 hAW
  have hC4 := (_root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.degree_zero_part_chart S hSgr C3 hC3 hk τ hτ hτS w c hc hxS L hL1 hL2 a0).symm
  exact _root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.uniformizer_isUnit _ hWgr hWN τ hτ hτW Sj hAW hSj hloc _ hC4 q

end

attribute [local instance] _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.algebraFunctionField

variable {k : Type u} [Field k] {s j : ℕ}

set_option maxHeartbeats 800000 in
def _root_.Desingularization.FunctorialResolution.LaurentCharts.SquareGenerators.chartPiece [PerfectField k] (R : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule k s j) (W : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s) {w : W.variety.X} (G : _root_.Desingularization.FunctorialResolution.GoodSetups.GoodSetup R W w)
    [IsDomain Γ(W.variety.X, ⊤)] (C : _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ChainData Γ(W.variety.X, ⊤) (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField Γ(W.variety.X, ⊤) G.rank))
    (O : Subalgebra k (FractionRing Γ(W.variety.X, ⊤))) (l : Fin G.rank → FractionRing Γ(W.variety.X, ⊤))
    (Gn : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing Γ(W.variety.X, ⊤)) G.rank)) (cn : FractionRing Γ(W.variety.X, ⊤)) (nn : Fin G.rank → ℤ)
    (hA : _root_.Desingularization.FunctorialResolution.LaurentCharts.IsAdmissibleChart R W G O l) (hGnfin : Gn.Finite)
    (hGnhom : ∀ g ∈ Gn, ∃ (n : Fin G.rank → ℤ) (c : FractionRing Γ(W.variety.X, ⊤)), c ≠ 0 ∧ g = single n c)
    (hGnY : Gn ⊆ _root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l) (hcn : cn ≠ 0) (hnn : single nn cn ∈ Gn)
    (hGnspan : Submodule.span (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l) Gn =
      Submodule.span (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l) (Set.image2 (· * ·) (_root_.Desingularization.FunctorialResolution.LaurentCharts.secondGeneratorSet C (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l)) (_root_.Desingularization.FunctorialResolution.LaurentCharts.secondGeneratorSet C (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l))))
    (he : ∃ e : ℕ, ∀ a ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.singularLocusIdeal R W ^ e,
      single 0 (algebraMap Γ(W.variety.X, ⊤) (FractionRing Γ(W.variety.X, ⊤)) a) ∈ Submodule.span (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l) Gn)
    (hl0 : ∀ D, l D ≠ 0)
    (i : Fin C.chartCount) (l' : Fin (C.centerCount i)) (g0 : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField Γ(W.variety.X, ⊤) G.rank) (hg0 : _root_.Desingularization.FunctorialResolution.LaurentCharts.IsHomogeneousFraction g0) (hg0m : g0 ∈ C.secondChartAlgebra i l')
    (hSY : _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField Γ(W.variety.X, ⊤) G.rank '' (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedGradedBlowup (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l) Gn cn nn : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing Γ(W.variety.X, ⊤)) G.rank)) =
      _root_.Desingularization.FunctorialResolution.LaurentCharts.laurentIntegralPart (Algebra.adjoin Γ(W.variety.X, ⊤) ((C.secondChartAlgebra i l' : Set (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField Γ(W.variety.X, ⊤) G.rank)) ∪ {g0⁻¹})) (fun D => (l D)⁻¹))
    (ht : ∀ D, _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField Γ(W.variety.X, ⊤) G.rank (single (-(2 • Pi.single D 1)) ((l D)⁻¹)⁻¹) ∈
      Algebra.adjoin Γ(W.variety.X, ⊤) ((C.secondChartAlgebra i l' : Set (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField Γ(W.variety.X, ⊤) G.rank)) ∪ {g0⁻¹}))
    (wt : Fin (C.jetCount i l') → Fin G.rank → ℤ) (c : Fin (C.jetCount i l') → FractionRing Γ(W.variety.X, ⊤)) (hc : ∀ a, c a ≠ 0)
    (hxS : ∀ a, _root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.homogeneousGenerators wt c a ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedGradedBlowup (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l) Gn cn nn)
    (hxι : ∀ a, _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField Γ(W.variety.X, ⊤) G.rank (_root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.homogeneousGenerators wt c a) = C.jetGenerator i l' a)
    (hGJspan : Submodule.span (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedGradedBlowup (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l) Gn cn nn) (_root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.generatorProducts wt c) =
      Submodule.span (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedGradedBlowup (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l) Gn cn nn)
        (Set.image2 (· * ·) (_root_.Desingularization.FunctorialResolution.LaurentCharts.thirdGeneratorSet C (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedGradedBlowup (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l) Gn cn nn)) (_root_.Desingularization.FunctorialResolution.LaurentCharts.thirdGeneratorSet C (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedGradedBlowup (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l) Gn cn nn))))
    (hJe : ∀ a ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.singularLocusIdeal R W, ∃ N : ℕ, single 0 (algebraMap Γ(W.variety.X, ⊤) (FractionRing Γ(W.variety.X, ⊤)) a) ^ N ∈
      Submodule.span (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedGradedBlowup (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l) Gn cn nn) (_root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.generatorProducts wt c))
    (hAS : ∀ a : Γ(W.variety.X, ⊤), single 0 (algebraMap Γ(W.variety.X, ⊤) (FractionRing Γ(W.variety.X, ⊤)) a) ∈
      _root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedGradedBlowup (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l) Gn cn nn)
    (C4 : Subalgebra Γ(W.variety.X, ⊤) (FractionRing Γ(W.variety.X, ⊤))) (a0 : Fin (C.jetCount i l'))
    (hCa : (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.degreeZeroPart (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedGradedBlowup (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedGradedBlowup (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l) Gn cn nn) (_root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.generatorProducts wt c) (c a0 ^ 2) (2 • wt a0)) :
      Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing Γ(W.variety.X, ⊤)) G.rank)) = (fun x => single 0 x) '' (C4 : Set (FractionRing Γ(W.variety.X, ⊤))))
    (hOC4 : (O : Set (FractionRing Γ(W.variety.X, ⊤))) ⊆ C4)
    (x ψ : FractionRing Γ(W.variety.X, ⊤)) (hx : x ∈ C4) (hψ : ψ ∈ C4) (hx0 : x ≠ 0) (hψ0 : ψ ≠ 0)
    (cπ : FractionRing Γ(W.variety.X, ⊤)) (nπ : Fin G.rank → ℤ) (hcπ : cπ ≠ 0)
    (hπW : single nπ cπ ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedGradedBlowup (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedGradedBlowup (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l) Gn cn nn) (_root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.generatorProducts wt c) (c a0 ^ 2) (2 • wt a0))
    (hπ : ∃ hπ : single nπ cπ ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.piInverted (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedGradedBlowup (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedGradedBlowup (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l) Gn cn nn) (_root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.generatorProducts wt c) (c a0 ^ 2) (2 • wt a0)) x 0,
      Ideal.span {(⟨_, hπ⟩ : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.piInverted (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedGradedBlowup (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedGradedBlowup (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l) Gn cn nn) (_root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.generatorProducts wt c) (c a0 ^ 2) (2 • wt a0)) x 0)} =
        _root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.extendedRadical (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.piInverted (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedGradedBlowup (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedGradedBlowup (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l) Gn cn nn) (_root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.generatorProducts wt c) (c a0 ^ 2) (2 • wt a0)) x 0) (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.singularLocusIdeal R W)) :
    ∃ d : _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartConstruction.ChartDatum (FractionRing Γ(W.variety.X, ⊤)) k G.rank,
      _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartConstruction.IsConstructedChart R W G C (_root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.adjoinInv C4 (x * ψ)) d ∧ _root_.Desingularization.FunctorialResolution.LaurentCharts.IsPinnedChartDatum R W G C d := by
  have hxψ : x * ψ ∈ C4 := C4.mul_mem hx hψ
  have hxψ0 : x * ψ ≠ 0 := mul_ne_zero hx0 hψ0
  have hmemW : ∀ y ∈ C4, (single 0 y : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing Γ(W.variety.X, ⊤)) G.rank) ∈
      _root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedGradedBlowup (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedGradedBlowup (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l) Gn cn nn) (_root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.generatorProducts wt c) (c a0 ^ 2) (2 • wt a0) := fun y hy => by
    have h : (single 0 y : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing Γ(W.variety.X, ⊤)) G.rank) ∈
        (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.degreeZeroPart (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedGradedBlowup (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedGradedBlowup (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l) Gn cn nn) (_root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.generatorProducts wt c) (c a0 ^ 2) (2 • wt a0)) :
          Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing Γ(W.variety.X, ⊤)) G.rank)) := by
      rw [hCa]; exact ⟨y, hy, rfl⟩
    exact h.1
  have hAW : ∀ a : Γ(W.variety.X, ⊤), single 0 (algebraMap Γ(W.variety.X, ⊤) (FractionRing Γ(W.variety.X, ⊤)) a) ∈
      _root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedGradedBlowup (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedGradedBlowup (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l) Gn cn nn) (_root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.generatorProducts wt c) (c a0 ^ 2) (2 • wt a0) :=
    fun a => _root_.Desingularization.FunctorialResolution.LaurentCharts.GradedCharts.le_normalizedGradedBlowup _ _ _ _ (hAS a)
  have hr := _root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.extendedRadical_localization _ (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.singularLocusIdeal R W) hAW x ψ hx0 hψ0 (hmemW x hx) (hmemW ψ hψ) _ hπ.fst hπ.snd
  have hPL := _root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.pipeLink_localization C (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedGradedBlowup (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l) Gn cn nn) (fun D => (l D)⁻¹) (fun D => inv_ne_zero (hl0 D))
    i l' g0 hg0 hg0m hSY ht wt c hc hxS hxι a0 (x * ψ) hxψ0 (hmemW _ hxψ)
  have hCn := _root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.degreeZero_offZ_eq _ C4 hCa hxψ hxψ0
  exact _root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.isConstructedChart_of R W G C O l Gn cn nn hA hGnfin hGnhom hGnY hcn hnn hGnspan he wt c hc hxS hGJspan hJe a0
    (x * ψ) hxψ0 (hmemW _ hxψ) hPL _ hCn (fun y hy => _root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.le_adjoinInv C4 _ (hOC4 hy))
    cπ nπ hcπ hπW hr

end

end Desingularization.FunctorialResolution.LaurentCharts.SquareGenerators.GeneratorsAvoidingPrimes
