import Desingularization.FunctorialResolution.FiberPointConstruction.ChainData
import Desingularization.FunctorialResolution.GoodSetups.Definitions
import Desingularization.FunctorialResolution.GradedLaurentCharts.ChainData
import Desingularization.FunctorialResolution.GradedLaurentCharts.ChartChains
import Desingularization.FunctorialResolution.GradedLaurentCharts.DegreeZeroParts
import Desingularization.FunctorialResolution.GradedLaurentCharts.IteratedInversionData
import Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebraGradings
import Desingularization.FunctorialResolution.GradedLaurentCharts.NormalizedBlowupQuotient.TauTwist
import Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.AdjoinInverse
import Desingularization.FunctorialResolution.LaurentCharts.ChainSettings
import Desingularization.FunctorialResolution.LaurentCharts.ChartConstruction.ChartConstruction
import Desingularization.FunctorialResolution.LaurentCharts.Definitions
import Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.MonomialFractionField
import Desingularization.FunctorialResolution.LaurentCharts.GradedCharts.FiniteGeneration
import Desingularization.FunctorialResolution.LaurentCharts.GradedCharts.GradedSubalgebras
import Desingularization.FunctorialResolution.LaurentCharts.NormalizedLaurentCharts
import Desingularization.FunctorialResolution.LaurentCharts.SquareGenerators.DegreeZeroSquares
import Desingularization.FunctorialResolution.LaurentCharts.SquareGenerators.GeneratorsAvoidingPrimes
import Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.DegreeZeroCharts
import Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.GeneratorProducts
import Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.IntegralHull.HomogeneousGenerators
import Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.PairwiseProducts
import Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.RadicalLocalization.RadicalLocalization
import Desingularization.FunctorialResolution.LocalCanonicalChains
import Desingularization.FunctorialResolution.NormalizedReesAlgebra.Definitions
import Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule.PrincipalizationInputs
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
namespace Desingularization.FunctorialResolution.LaurentCharts.SquareGenerators.Existence
universe u

section

open AlgebraicGeometry AddMonoidAlgebra

section

section

variable {A : Type u} [CommRing A] [IsDomain A] {r : ℕ} {k : Type u} [Field k] [Algebra k (FractionRing A)]

def _root_.Desingularization.FunctorialResolution.LaurentCharts.SquareGenerators.IsGoodGenerator (S : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)) (Sj : Ideal A) (x : FractionRing A) : Prop :=
  x ≠ 0 ∧ ∃ (cπ : FractionRing A) (nπ : Fin r → ℤ), cπ ≠ 0 ∧ single nπ cπ ∈ S ∧
    ∃ hπ : single nπ cπ ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.piInverted S x 0, Ideal.span {(⟨_, hπ⟩ : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.piInverted S x 0)} = _root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.extendedRadical (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.piInverted S x 0) Sj

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.SquareGenerators.mul_mem_span_image2_mul {B : Type u} [CommRing B] {k₀ : Type u} [Field k₀] [Algebra k₀ B] (S : Subalgebra k₀ B)
    (X : Set B) {y z : B} (hy : y ∈ Submodule.span S X) (hz : z ∈ Submodule.span S X) :
    y * z ∈ Submodule.span S (Set.image2 (· * ·) X X) := by
  rw [← _root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.span_image2_mul_span]
  exact Submodule.subset_span ⟨y, hy, z, hz, rfl⟩

end

attribute [local instance] _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.algebraFunctionField

variable {k : Type u} [Field k]

set_option maxHeartbeats 800000 in
private def generatorListOfChart [PerfectField k] {s j : ℕ} (R : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule k s j) (W : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s) {w : W.variety.X}
    (G : _root_.Desingularization.FunctorialResolution.GoodSetups.GoodSetup R W w) [hd : IsDomain Γ(W.variety.X, ⊤)] (C : _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ChainData Γ(W.variety.X, ⊤) (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField Γ(W.variety.X, ⊤) G.rank))
    (hC : _root_.Desingularization.FunctorialResolution.LaurentCharts.HasChainSetting R W G C) (C3 : Subalgebra Γ(W.variety.X, ⊤) (FractionRing Γ(W.variety.X, ⊤)))
    (O : Subalgebra k (FractionRing Γ(W.variety.X, ⊤))) (l : Fin G.rank → FractionRing Γ(W.variety.X, ⊤))
    (Gn : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing Γ(W.variety.X, ⊤)) G.rank)) (cn : FractionRing Γ(W.variety.X, ⊤)) (nn : Fin G.rank → ℤ)
    (hY : _root_.Desingularization.FunctorialResolution.LaurentCharts.IsThirdChartDatum R W G C C3 O l Gn cn nn) :
    ∃ L : List (FractionRing Γ(W.variety.X, ⊤)), L ≠ [] ∧ (∀ g ∈ L, g ∈ C3 ∧ g ≠ 0) ∧
      (∃ e' : ℕ, ∀ a ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.singularLocusIdeal R W ^ e', algebraMap Γ(W.variety.X, ⊤) (FractionRing Γ(W.variety.X, ⊤)) a ∈
        Submodule.span C3 {g | g ∈ L}) ∧
      _root_.Desingularization.FunctorialResolution.LaurentCharts.IsPinnedThirdChartList R W G C C3 L ∧
      ∀ idx < L.length, ∃ H : List (FractionRing Γ(W.variety.X, ⊤)), H ≠ [] ∧
        (∀ h ∈ H, h ∈ _root_.Desingularization.FunctorialResolution.normalizedBlowupSubalgebra (C3 : Set (FractionRing Γ(W.variety.X, ⊤))) {g | g ∈ L} (L.getD idx 1) ∧ h ≠ 0) ∧
        (1 : FractionRing Γ(W.variety.X, ⊤)) ∈ Submodule.span (_root_.Desingularization.FunctorialResolution.normalizedBlowupSubalgebra (C3 : Set (FractionRing Γ(W.variety.X, ⊤)))
          {g | g ∈ L} (L.getD idx 1)) {h | h ∈ H} ∧
        ∀ q < H.length, ∃ d : _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartConstruction.ChartDatum (FractionRing Γ(W.variety.X, ⊤)) k G.rank,
          _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartConstruction.IsConstructedChart R W G C (_root_.Desingularization.FunctorialResolution.normalizedBlowupSubalgebra (_root_.Desingularization.FunctorialResolution.normalizedBlowupSubalgebra (C3 : Set (FractionRing Γ(W.variety.X, ⊤))) {g | g ∈ L}
            (L.getD idx 1) : Set (FractionRing Γ(W.variety.X, ⊤))) {h | h ∈ H} (H.getD q 1)) d ∧ _root_.Desingularization.FunctorialResolution.LaurentCharts.IsPinnedChartDatum R W G C d := by
  obtain ⟨La, Ls, Lb, Le, Nn, ee, hS⟩ := hC
  obtain ⟨⟨hOK, -⟩, -, -, hH, hSnc, -⟩ := hS
  have hY0 := hY
  obtain ⟨hA, hGnfin, hGnhom, hGnY, hcn, hnn, hGnspan, he, hlink, hC3⟩ := hY
  obtain ⟨i, l', g0, hg0, hg0m, hSY, ht⟩ := hlink
  obtain ⟨-, -, -, hJX, -, -, heJ, -, hcompJ⟩ := hOK
  obtain ⟨hAO, s', hs'S, hs'0, -⟩ := _root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.base_mem_and_exists_center_ratio R W G hA
  have hl0 : ∀ D, l D ≠ 0 := hA.2.1
  have hlO : ∀ D, l D ∈ O := fun D => (hA.2.2.2.2.2.2.choose_spec.2.2.2 D).1
  have hYspec := _root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart_properties k (FractionRing Γ(W.variety.X, ⊤)) G.rank O l hl0 hlO
  obtain ⟨hYfg, hYfrac⟩ := _root_.Desingularization.FunctorialResolution.LaurentCharts.GradedCharts.normalizedLaurentChart_fg O l hA.2.2.1 hA.2.2.2.1
  have hGnhom' : ∀ g ∈ Gn, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneous g := fun g hg => by
    obtain ⟨n, c', -, rfl⟩ := hGnhom g hg
    exact _root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.isHomEl_single n c'
  have hSgr : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsGradedSubalgebra (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedGradedBlowup (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l) Gn cn nn) := _root_.Desingularization.FunctorialResolution.LaurentCharts.GradedCharts.normalizedGradedBlowup_isGradedSubalgebra _ hYspec.1 Gn hGnhom' cn nn
  have hYS : _root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l ≤ _root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedGradedBlowup (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l) Gn cn nn := _root_.Desingularization.FunctorialResolution.LaurentCharts.GradedCharts.le_normalizedGradedBlowup _ _ _ _
  have hSfg : (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedGradedBlowup (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l) Gn cn nn).FG := _root_.Desingularization.FunctorialResolution.LaurentCharts.GradedCharts.normalizedGradedBlowup_fg _ hYfg hYfrac Gn hGnfin cn nn
  have hSfrac : _root_.Desingularization.FunctorialResolution.LaurentCharts.GradedCharts.IsLaurentFractionSubalgebra (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedGradedBlowup (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l) Gn cn nn) := hYfrac.mono hYS
  have hSN : IsNoetherianRing (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedGradedBlowup (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l) Gn cn nn) := by
    have : Algebra.FiniteType k (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedGradedBlowup (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l) Gn cn nn) := (Subalgebra.fg_iff_finiteType _).1 hSfg
    exact Algebra.FiniteType.isNoetherianRing k _
  have hτ : ∀ D, (fun D => (l D)⁻¹) D ≠ 0 := fun D => inv_ne_zero (hl0 D)
  have hτS : ∀ D, single (2 • Pi.single D 1) ((fun D => (l D)⁻¹) D) ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedGradedBlowup (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l) Gn cn nn ∧
      single (-(2 • Pi.single D 1)) ((fun D => (l D)⁻¹) D)⁻¹ ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedGradedBlowup (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l) Gn cn nn := fun D => by
    obtain ⟨-, h1, h2⟩ := hYspec.2.1 D
    refine ⟨hYS h1, ?_⟩
    simp only [inv_inv]
    exact hYS h2
  have hOY : ∀ x ∈ O, (single 0 x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing Γ(W.variety.X, ⊤)) G.rank) ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l := fun x hx =>
    _root_.Desingularization.FunctorialResolution.LaurentCharts.mem_normalizedLaurentChart_of_mem_adjoin (Algebra.subset_adjoin (Or.inl (Or.inl (Or.inl ⟨x, hx, rfl⟩))))
  have hOC3 : ∀ x ∈ O, x ∈ C3 := fun x hx => by
    have h : (single 0 x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing Γ(W.variety.X, ⊤)) G.rank) ∈
        (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.degreeZeroPart (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedGradedBlowup (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l) Gn cn nn) : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing Γ(W.variety.X, ⊤)) G.rank)) :=
      ⟨hYS (hOY x hx), _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalizedBlowupQuotient.single_zero_mem_constants _⟩
    rw [← hC3] at h
    obtain ⟨y, hy, hyx⟩ := h
    rwa [_root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.SquareProducts.single_zero_injective hyx] at hy
  have hk : ∀ c : k, algebraMap k (FractionRing Γ(W.variety.X, ⊤)) c ∈ C3 := fun c => hOC3 _ (O.algebraMap_mem c)
  have hAS : ∀ a : Γ(W.variety.X, ⊤), single 0 (algebraMap Γ(W.variety.X, ⊤) (FractionRing Γ(W.variety.X, ⊤)) a) ∈
      _root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedGradedBlowup (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l) Gn cn nn := fun a => hYS (hOY _ (hAO a))
  have hX1 : (C.secondChartAlgebra i l' : Set (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField Γ(W.variety.X, ⊤) G.rank)) ⊆
      Algebra.adjoin Γ(W.variety.X, ⊤) ((C.secondChartAlgebra i l' : Set (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField Γ(W.variety.X, ⊤) G.rank)) ∪ {g0⁻¹}) :=
    fun x hx => Algebra.subset_adjoin (Or.inl hx)
  obtain ⟨wt, c, hc, hxS, hxι⟩ := _root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.exists_homogeneous_generators C (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedGradedBlowup (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l) Gn cn nn) (fun D => (l D)⁻¹) i l' _ hSY hX1
    (fun a => (hJX i l' a).1) (fun a => hH.2.2 i l' a)
  have hjy := _root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.secondCenter_eq_span C (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedGradedBlowup (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l) Gn cn nn) (fun D => (l D)⁻¹) i l' _ hSY hX1
    (fun i2 l2 => hcompJ i l' i2 l2) wt c hxS hxι
  obtain ⟨L, hLsq, hLmem, hLspan⟩ := _root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.exists_degreeZero_generator_list (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedGradedBlowup (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l) Gn cn nn) hSgr hSN C3 hC3
    (fun D => (l D)⁻¹) hτ hτS wt c hc hxS
  have hL2 : ∀ z ∈ L, single 0 z ∈ Submodule.span (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedGradedBlowup (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l) Gn cn nn) (_root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.generatorProducts wt c) := fun z hz => by
    have h : z ∈ (Submodule.span C3 {z | z ∈ L} : Set (FractionRing Γ(W.variety.X, ⊤))) := Submodule.subset_span hz
    rw [hLspan] at h
    exact h
  obtain ⟨e0, he0⟩ := heJ
  have hι₀A : ∀ a : Γ(W.variety.X, ⊤), _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField Γ(W.variety.X, ⊤) G.rank (single 0 (algebraMap Γ(W.variety.X, ⊤) (FractionRing Γ(W.variety.X, ⊤)) a)) =
      algebraMap Γ(W.variety.X, ⊤) (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField Γ(W.variety.X, ⊤) G.rank) a := fun a => by
    rw [_root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField_constant, ← MvPolynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply]
  have hJ0 : ∀ a ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.singularLocusIdeal R W ^ e0, single 0 (algebraMap Γ(W.variety.X, ⊤) (FractionRing Γ(W.variety.X, ⊤)) a) ∈
      Submodule.span (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedGradedBlowup (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l) Gn cn nn) (Set.range (_root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.homogeneousGenerators wt c)) := fun a ha => by
    have hmem : single 0 (algebraMap Γ(W.variety.X, ⊤) (FractionRing Γ(W.variety.X, ⊤)) a) ∈
        _root_.Desingularization.FunctorialResolution.LaurentCharts.thirdGeneratorSet C (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedGradedBlowup (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l) Gn cn nn) := by
      refine ⟨hAS a, fun i2 l2 => ?_⟩
      rw [hι₀A]
      exact _root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.mem_span_of_subset_ring (fun x hx => Algebra.subset_adjoin (Or.inr hx)) (he0 i2 l2 a ha)
    rw [hjy] at hmem
    exact hmem
  have hJ2 : ∀ a ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.singularLocusIdeal R W ^ (e0 + e0), single 0 (algebraMap Γ(W.variety.X, ⊤) (FractionRing Γ(W.variety.X, ⊤)) a) ∈
      Submodule.span (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedGradedBlowup (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l) Gn cn nn) (_root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.generatorProducts wt c) := fun a ha => by
    rw [pow_add] at ha
    refine Submodule.mul_induction_on ha (fun x hx y hy => ?_) (fun x y hx hy => ?_)
    · rw [map_mul, ← add_zero (0 : Fin G.rank → ℤ), ← single_mul_single]
      exact _root_.Desingularization.FunctorialResolution.LaurentCharts.SquareGenerators.mul_mem_span_image2_mul _ _ (hJ0 x hx) (hJ0 y hy)
    · rw [map_add, single_add]
      exact Submodule.add_mem _ hx hy
  have hJe : ∀ a ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.singularLocusIdeal R W, ∃ N : ℕ, single 0 (algebraMap Γ(W.variety.X, ⊤) (FractionRing Γ(W.variety.X, ⊤)) a) ^ N ∈
      Submodule.span (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedGradedBlowup (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l) Gn cn nn) (_root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.generatorProducts wt c) := fun a ha => by
    refine ⟨e0 + e0, ?_⟩
    rw [single_pow, nsmul_zero, ← map_pow]
    exact hJ2 _ (Ideal.pow_mem_pow ha _)
  have hGJspan : Submodule.span (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedGradedBlowup (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l) Gn cn nn) (_root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.generatorProducts wt c) =
      Submodule.span (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedGradedBlowup (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l) Gn cn nn)
        (Set.image2 (· * ·) (_root_.Desingularization.FunctorialResolution.LaurentCharts.thirdGeneratorSet C (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedGradedBlowup (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l) Gn cn nn)) (_root_.Desingularization.FunctorialResolution.LaurentCharts.thirdGeneratorSet C (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedGradedBlowup (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l) Gn cn nn))) := by
    rw [hjy, _root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.span_image2_mul_span]
    rfl
  have hSj : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.singularLocusIdeal R W ≠ ⊥ := fun hb => hs'0 (by
    have h := hs'S
    rw [hb] at h
    exact (Submodule.mem_bot _).1 h)
  refine ⟨L, ?_, hLmem, ⟨e0 + e0, fun a ha => ?_⟩, ?_, ?_⟩
  · intro hnil
    have h : algebraMap Γ(W.variety.X, ⊤) (FractionRing Γ(W.variety.X, ⊤)) (s' ^ (e0 + e0)) ∈
        {z | single 0 z ∈ Submodule.span (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedGradedBlowup (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l) Gn cn nn) (_root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.generatorProducts wt c)} :=
      hJ2 _ (Ideal.pow_mem_pow hs'S _)
    rw [← hLspan, hnil] at h
    have hemp : {g : FractionRing Γ(W.variety.X, ⊤) | g ∈ ([] : List (FractionRing Γ(W.variety.X, ⊤)))} = ∅ := by
      ext x; simp
    rw [hemp, Submodule.span_empty] at h
    have h0 : algebraMap Γ(W.variety.X, ⊤) (FractionRing Γ(W.variety.X, ⊤)) (s' ^ (e0 + e0)) = 0 := (Submodule.mem_bot _).1 h
    exact pow_ne_zero _ hs'0 ((IsFractionRing.injective Γ(W.variety.X, ⊤) (FractionRing Γ(W.variety.X, ⊤)))
      (h0.trans (map_zero _).symm))
  · have h : algebraMap Γ(W.variety.X, ⊤) (FractionRing Γ(W.variety.X, ⊤)) a ∈
        {z | single 0 z ∈ Submodule.span (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedGradedBlowup (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l) Gn cn nn) (_root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.generatorProducts wt c)} := hJ2 a ha
    rw [← hLspan] at h
    exact h
  · refine ⟨O, l, Gn, cn, nn, hY0, 1, fun _ : Fin 1 => (1 : FractionRing Γ(W.variety.X, ⊤)),
      fun _ : Fin 1 => (1 : FractionRing Γ(W.variety.X, ⊤)), fun _ => ⟨C3.one_mem, C3.one_mem⟩, ?_, fun _ => ?_⟩
    · rw [Fin.sum_univ_one, mul_one]
    exact _root_.Desingularization.FunctorialResolution.LaurentCharts.SquareGenerators.span_eq_degreeZeroSquares_of_one C (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedGradedBlowup (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l) Gn cn nn) C3 L (Set.range (_root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.homogeneousGenerators wt c)) hjy hLspan
  · intro idx hidx
    have hgL : L.getD idx 1 ∈ L := by
      rw [List.getD_eq_getElem _ _ hidx]; exact List.getElem_mem hidx
    have hg0' : L.getD idx 1 ≠ 0 := (hLmem _ hgL).2
    have hsq0 : ∀ a, _root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.squareCoeff (fun D => (l D)⁻¹) (c a) (wt a) ≠ 0 := fun a => (hLmem _ (hLsq a)).2
    have hHa : ∀ a, ∃ Ha : List (FractionRing Γ(W.variety.X, ⊤)), (∀ x ∈ Ha, x ∈ _root_.Desingularization.FunctorialResolution.normalizedBlowupSubalgebra
        (C3 : Set (FractionRing Γ(W.variety.X, ⊤))) {z | z ∈ L} (_root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.squareCoeff (fun D => (l D)⁻¹) (c a) (wt a)) ∧
        _root_.Desingularization.FunctorialResolution.LaurentCharts.SquareGenerators.IsGoodGenerator (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedGradedBlowup (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedGradedBlowup (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l) Gn cn nn) (_root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.generatorProducts wt c) (c a ^ 2) (2 • wt a)) (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.singularLocusIdeal R W) x) ∧
        (1 : FractionRing Γ(W.variety.X, ⊤)) ∈ Submodule.span (_root_.Desingularization.FunctorialResolution.normalizedBlowupSubalgebra (C3 : Set (FractionRing Γ(W.variety.X, ⊤)))
          {z | z ∈ L} (_root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.squareCoeff (fun D => (l D)⁻¹) (c a) (wt a))) {x | x ∈ Ha} := fun a =>
      _root_.Desingularization.FunctorialResolution.LaurentCharts.SquareGenerators.exists_list_one_mem_span_of_primes _ (_root_.Desingularization.FunctorialResolution.LaurentCharts.SquareGenerators.IsGoodGenerator (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedGradedBlowup (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedGradedBlowup (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l) Gn cn nn) (_root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.generatorProducts wt c) (c a ^ 2) (2 • wt a)) (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.singularLocusIdeal R W))
        (_root_.Desingularization.FunctorialResolution.LaurentCharts.SquareGenerators.generatorsAvoidingPrimes C (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.singularLocusIdeal R W) hSnc hSj (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedGradedBlowup (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l) Gn cn nn) hSgr hSfg hSfrac hAS C3 hC3 hk
          (fun D => (l D)⁻¹) hτ hτS i l' g0 hg0 hg0m hSY ht wt c hc hxS hxι L hLsq hL2 a)
    choose Ha hHa hHa1 using hHa
    obtain ⟨H, hHne, hHmem, hH1, hHloc⟩ := _root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.exists_common_refinement_of_unit_cover
      (_root_.Desingularization.FunctorialResolution.normalizedBlowupSubalgebra (C3 : Set (FractionRing Γ(W.variety.X, ⊤))) {z | z ∈ L} (L.getD idx 1))
      (fun a => _root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.squareCoeff (fun D => (l D)⁻¹) (c a) (wt a) * (L.getD idx 1)⁻¹)
      (fun a => L.getD idx 1 * (_root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.squareCoeff (fun D => (l D)⁻¹) (c a) (wt a))⁻¹)
      (fun a => _root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.mul_inv_mem_normalizedBlowupSubalgebra (hLsq a)) (fun a => mul_ne_zero (hsq0 a) (inv_ne_zero hg0'))
      (fun a => by rw [mul_assoc, ← mul_assoc ((L.getD idx 1)⁻¹), inv_mul_cancel₀ hg0', one_mul, mul_inv_cancel₀ (hsq0 a)])
      (_root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.span_squares_eq_top (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedGradedBlowup (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l) Gn cn nn) hSgr C3 hC3 (fun D => (l D)⁻¹) hτ hτS wt c hc hxS L hLsq hL2
        (L.getD idx 1) hgL hg0')
      (fun a => _root_.Desingularization.FunctorialResolution.normalizedBlowupSubalgebra (C3 : Set (FractionRing Γ(W.variety.X, ⊤))) {z | z ∈ L} (_root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.squareCoeff (fun D => (l D)⁻¹) (c a) (wt a)))
      (fun a => _root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.mul_inv_mem_normalizedBlowupSubalgebra hgL)
      (fun a => _root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.localization_swap C3 L (L.getD idx 1) _ hgL (hLsq a) hg0' (hsq0 a))
      Ha (fun a x hx => ⟨(hHa a x hx).1, (hHa a x hx).2.1⟩) hHa1
    refine ⟨H, hHne, hHmem, hH1, fun q hq => ?_⟩
    have hη : H.getD q 1 ∈ H := by
      rw [List.getD_eq_getElem _ _ hq]; exact List.getElem_mem hq
    obtain ⟨a, x, hxHa, hloc⟩ := hHloc _ hη
    have hchart : _root_.Desingularization.FunctorialResolution.normalizedBlowupSubalgebra (_root_.Desingularization.FunctorialResolution.normalizedBlowupSubalgebra (C3 : Set (FractionRing Γ(W.variety.X, ⊤))) {g | g ∈ L}
        (L.getD idx 1) : Set (FractionRing Γ(W.variety.X, ⊤))) {h | h ∈ H} (H.getD q 1) =
        _root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.adjoinInv
          (_root_.Desingularization.FunctorialResolution.normalizedBlowupSubalgebra (C3 : Set (FractionRing Γ(W.variety.X, ⊤))) {z | z ∈ L} (_root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.squareCoeff (fun D => (l D)⁻¹) (c a) (wt a)))
          (x * (L.getD idx 1 * (_root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.squareCoeff (fun D => (l D)⁻¹) (c a) (wt a))⁻¹)) :=
      (_root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.normalizedBlowupSubalgebra_eq_adjoinInv_of_unit _ (fun y hy => _root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.mem_normalizedBlowupSubalgebra_of_isIntegral _ _ _ y hy) H (fun y hy => (hHmem y hy).1) hH1 hη (hHmem _ hη).2).trans hloc
    have hxC := (hHa a x hxHa).1
    have hgood := (hHa a x hxHa).2
    refine _root_.Desingularization.FunctorialResolution.LaurentCharts.SquareGenerators.prop_of_eq (P := fun X => ∃ d : _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartConstruction.ChartDatum (FractionRing Γ(W.variety.X, ⊤)) k G.rank, _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartConstruction.IsConstructedChart R W G C X d ∧ _root_.Desingularization.FunctorialResolution.LaurentCharts.IsPinnedChartDatum R W G C d)
      hchart.symm ?_
    exact _root_.Desingularization.FunctorialResolution.LaurentCharts.SquareGenerators.chartPiece R W G C O l Gn cn nn hA hGnfin hGnhom hGnY hcn hnn hGnspan he hl0 i l' g0 hg0 hg0m hSY ht wt c hc
      hxS hxι hGJspan hJe hAS _ a
      (_root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.degree_zero_part_chart (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedGradedBlowup (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l) Gn cn nn) hSgr C3 hC3 hk (fun D => (l D)⁻¹) hτ hτS wt c hc hxS L hLsq hL2 a)
      (fun y hy => _root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.mem_normalizedBlowupSubalgebra_of_mem (hOC3 y hy)) x _ hxC (_root_.Desingularization.FunctorialResolution.LaurentCharts.SquaredChartGenerators.mul_inv_mem_normalizedBlowupSubalgebra hgL) hgood.1
      (mul_ne_zero hg0' (inv_ne_zero (hsq0 a))) hgood.2.choose hgood.2.choose_spec.choose
      hgood.2.choose_spec.choose_spec.1 hgood.2.choose_spec.choose_spec.2.1 hgood.2.choose_spec.choose_spec.2.2

end

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.exists_squareSpanGenerators : _root_.Desingularization.FunctorialResolution.LaurentCharts.ThirdStepChartsExist.{u} := by
  intro k _ _ p _ _ s j R W w G
  exact fun C hC C3 O l Gn cn nn hY => generatorListOfChart (k := k) (hd := G.isDomain) R W G C hC C3 O l Gn cn nn hY

end

end Desingularization.FunctorialResolution.LaurentCharts.SquareGenerators.Existence
