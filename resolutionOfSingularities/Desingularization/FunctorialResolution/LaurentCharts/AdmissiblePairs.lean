import Desingularization.FunctorialResolution.FiberPointConstruction.ChainData
import Desingularization.FunctorialResolution.GoodSetups.Definitions
import Desingularization.FunctorialResolution.GradedLaurentCharts.ChainData
import Desingularization.FunctorialResolution.GradedLaurentCharts.ChartChains
import Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebraGradings
import Desingularization.FunctorialResolution.LaurentCharts.ChainSettings
import Desingularization.FunctorialResolution.LaurentCharts.ChartConstruction.ChartConstruction
import Desingularization.FunctorialResolution.LaurentCharts.ChartRatios.RatioSetsAndVertexMonomials
import Desingularization.FunctorialResolution.LaurentCharts.Definitions
import Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.MonomialFractionField
import Desingularization.FunctorialResolution.NormalizedChartPairs.AdmissibleElements
import Desingularization.FunctorialResolution.NormalizedReesAlgebra.Definitions
import Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule.PrincipalizationInputs
import Desingularization.FunctorialResolution.SquareRootChartPairs.RootChartGenerators
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
namespace Desingularization.FunctorialResolution.LaurentCharts.AdmissiblePairs
universe u

section

open AlgebraicGeometry AddMonoidAlgebra

attribute [local instance] _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.algebraFunctionField

variable {k : Type u} [Field k] {s j : ℕ}

private theorem exists_common_denominator_of_admissible (R : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule k s j) (W : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s) {w : W.variety.X} (G : _root_.Desingularization.FunctorialResolution.GoodSetups.GoodSetup R W w)
    [IsDomain Γ(W.variety.X, ⊤)] {O O' : Subalgebra k (FractionRing Γ(W.variety.X, ⊤))}
    {l l' : Fin G.rank → FractionRing Γ(W.variety.X, ⊤)} (hA : _root_.Desingularization.FunctorialResolution.LaurentCharts.IsAdmissibleChart R W G O l) (hA' : _root_.Desingularization.FunctorialResolution.LaurentCharts.IsAdmissibleChart R W G O' l') :
    ∃ E ∈ O, E ≠ 0 ∧ E⁻¹ ∈ O' ∧ O' ≤ Algebra.adjoin k ((O : Set (FractionRing Γ(W.variety.X, ⊤))) ∪ {E⁻¹}) ∧
      ∀ D, l D / l' D ∈ Algebra.adjoin k ((O : Set (FractionRing Γ(W.variety.X, ⊤))) ∪ O') := by
  obtain ⟨⟨c, s1, α, δ, Of, φ, hc0, hs0, hα0, hδ0, hc, hs, hα, hδ, hrs, -, -, -, hO, hl⟩, -, -, -, hgood, -⟩ := hA
  obtain ⟨⟨c', s1', α', δ', Of', φ', hc0', hs0', hα0', hδ0', hc', hs', hα', hδ', hrs', hint', hφ', hφ0', hO', hl'⟩,
    -, -, -, -, -⟩ := hA'
  have rs : ∀ z ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.chartRatioSet (G.chartIdeal ^ 1 * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.singularLocusIdeal R W ^ 1) G.baseIdeal (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.singularLocusIdeal R W) G.componentIdeal G.degree 1 c s1 α δ, z ∈ O := fun z hz => by
    rw [hO]; exact Algebra.subset_adjoin (Or.inl (hrs hz))
  have rs' : ∀ z ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.chartRatioSet (G.chartIdeal ^ 1 * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.singularLocusIdeal R W ^ 1) G.baseIdeal (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.singularLocusIdeal R W) G.componentIdeal G.degree 1 c' s1' α' δ', z ∈ O' :=
    fun z hz => by rw [hO']; exact Algebra.subset_adjoin (Or.inl (hrs' hz))
  have hφi' : φ'⁻¹ ∈ O' := by rw [hO']; exact Algebra.subset_adjoin (Or.inr rfl)
  exact _root_.Desingularization.FunctorialResolution.SquareRootChartPairs.baseChart_pair hc0 hs0 hα0 hδ0 hc0' hs0' hα0' hδ0' hc hs hα hδ hc' hs' hα' hδ'
    (fun y hy => rs _ (Or.inl (Or.inl (Or.inl (Or.inr ⟨y, hy, rfl⟩)))))
    (fun y hy => rs _ (Or.inl (Or.inl (Or.inr ⟨y, hy, rfl⟩))))
    (fun D y hy => rs _ (Or.inl (Or.inr ⟨D, y, hy, rfl⟩)))
    (fun D y hy => rs _ (Or.inr ⟨D, y, hy, rfl⟩))
    (fun y hy => rs' _ (Or.inl (Or.inl (Or.inl (Or.inr ⟨y, hy, rfl⟩)))))
    (fun y hy => rs' _ (Or.inl (Or.inl (Or.inr ⟨y, hy, rfl⟩))))
    (fun D y hy => rs' _ (Or.inl (Or.inr ⟨D, y, hy, rfl⟩)))
    (fun D y hy => rs' _ (Or.inr ⟨D, y, hy, rfl⟩))
    (fun z hz => by
      rcases hz with (((h | h) | h) | h) | h
      · exact Or.inl (by rw [h, map_one, inv_one])
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr h))))
    hint' hφ' hφ0' hφi' (by rw [hO']) hgood.1 hl hl'

private theorem comparable_of_pinned_charts_of_domain (R : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule k s j) (W : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s) {w : W.variety.X} (G : _root_.Desingularization.FunctorialResolution.GoodSetups.GoodSetup R W w)
    [IsDomain Γ(W.variety.X, ⊤)] (C : _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ChainData Γ(W.variety.X, ⊤) (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField Γ(W.variety.X, ⊤) G.rank))
    (d d' : _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartConstruction.ChartDatum (FractionRing Γ(W.variety.X, ⊤)) k G.rank)
    (hd : _root_.Desingularization.FunctorialResolution.LaurentCharts.IsPinnedChartDatum R W G C d) (hd' : _root_.Desingularization.FunctorialResolution.LaurentCharts.IsPinnedChartDatum R W G C d') : _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartConstruction.PairCompatible d d' := by
  have hcn : d.firstCoeff ≠ 0 := hd.2.1
  have hg : (single d.firstDegree d.firstCoeff : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing Γ(W.variety.X, ⊤)) G.rank) ∈ d.firstGenerators := hd.2.2.1
  have hcn' : d'.firstCoeff ≠ 0 := hd'.2.1
  have hg' : (single d'.firstDegree d'.firstCoeff : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing Γ(W.variety.X, ⊤)) G.rank) ∈ d'.firstGenerators := hd'.2.2.1
  obtain ⟨E, hE, hE0, hEi, hO'le, hr⟩ := exists_common_denominator_of_admissible R W G hd.1 hd'.1
  obtain ⟨E', hE', hE0', hEi', hOle, hr'⟩ := exists_common_denominator_of_admissible R W G hd'.1 hd.1
  have hOO : Algebra.adjoin k ((d.baseAlgebra : Set (FractionRing Γ(W.variety.X, ⊤))) ∪ d'.baseAlgebra) =
      Algebra.adjoin k ((d.baseAlgebra : Set (FractionRing Γ(W.variety.X, ⊤))) ∪ {E⁻¹}) :=
    le_antisymm (Algebra.adjoin_le (Set.union_subset (fun x hx => Algebra.subset_adjoin (Or.inl hx)) hO'le))
      (Algebra.adjoin_le (Set.union_subset (fun x hx => Algebra.subset_adjoin (Or.inl hx))
        (Set.singleton_subset_iff.2 (Algebra.subset_adjoin (Or.inr hEi)))))
  have hOO' : Algebra.adjoin k ((d'.baseAlgebra : Set (FractionRing Γ(W.variety.X, ⊤))) ∪ d.baseAlgebra) =
      Algebra.adjoin k ((d'.baseAlgebra : Set (FractionRing Γ(W.variety.X, ⊤))) ∪ {E'⁻¹}) :=
    le_antisymm (Algebra.adjoin_le (Set.union_subset (fun x hx => Algebra.subset_adjoin (Or.inl hx)) hOle))
      (Algebra.adjoin_le (Set.union_subset (fun x hx => Algebra.subset_adjoin (Or.inl hx))
        (Set.singleton_subset_iff.2 (Algebra.subset_adjoin (Or.inr hEi')))))
  have hrr : ∀ D, d'.boundaryEquation D / d.boundaryEquation D ∈ Algebra.adjoin k ((d.baseAlgebra : Set (FractionRing Γ(W.variety.X, ⊤))) ∪ d'.baseAlgebra) :=
    fun D => by rw [Set.union_comm]; exact hr' D
  have hrr' : ∀ D, d.boundaryEquation D / d'.boundaryEquation D ∈ Algebra.adjoin k ((d'.baseAlgebra : Set (FractionRing Γ(W.variety.X, ⊤))) ∪ d.baseAlgebra) :=
    fun D => by rw [Set.union_comm]; exact hr D
  refine ⟨⟨E, E⁻¹, E', E'⁻¹, hE, mul_inv_cancel₀ hE0, hE', mul_inv_cancel₀ hE0', hOO, hOO'⟩,
    fun D => ⟨hr D, hrr D⟩, ?_⟩
  have hYY : Algebra.adjoin k ((d.laurentChart : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing Γ(W.variety.X, ⊤)) G.rank)) ∪ d'.laurentChart) =
      Algebra.adjoin k ((d.laurentChart : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing Γ(W.variety.X, ⊤)) G.rank)) ∪ {single 0 E⁻¹}) :=
    _root_.Desingularization.FunctorialResolution.SquareRootChartPairs.adjoin_rootChart_pair_eq hE hE0 hd.1.2.1 hd'.1.2.1 hO'le (fun D => by rw [← hOO]; exact hr D)
      (fun D => by rw [← hOO]; exact hrr D) hEi
  have hYY' : Algebra.adjoin k ((d'.laurentChart : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing Γ(W.variety.X, ⊤)) G.rank)) ∪ d.laurentChart) =
      Algebra.adjoin k ((d'.laurentChart : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing Γ(W.variety.X, ⊤)) G.rank)) ∪ {single 0 E'⁻¹}) :=
    _root_.Desingularization.FunctorialResolution.SquareRootChartPairs.adjoin_rootChart_pair_eq hE' hE0' hd'.1.2.1 hd.1.2.1 hOle (fun D => by rw [← hOO']; exact hr' D)
      (fun D => by rw [← hOO']; exact hrr' D) hEi'
  have hεε : (single 0 E : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing Γ(W.variety.X, ⊤)) G.rank) * single 0 E⁻¹ = 1 := by
    rw [single_mul_single, add_zero, mul_inv_cancel₀ hE0]; rfl
  have hεε' : (single 0 E' : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing Γ(W.variety.X, ⊤)) G.rank) * single 0 E'⁻¹ = 1 := by
    rw [single_mul_single, add_zero, mul_inv_cancel₀ hE0']; rfl
  have hZ' : Algebra.adjoin k ((d.laurentChart : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing Γ(W.variety.X, ⊤)) G.rank)) ∪ d'.laurentChart) =
      Algebra.adjoin k ((d'.laurentChart : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing Γ(W.variety.X, ⊤)) G.rank)) ∪ {single 0 E'⁻¹}) := by
    rw [← hYY', Set.union_comm]
  have hsp : Submodule.span (Algebra.adjoin k ((d.laurentChart : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing Γ(W.variety.X, ⊤)) G.rank)) ∪ d'.laurentChart)) d.firstGenerators =
      Submodule.span (Algebra.adjoin k ((d.laurentChart : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing Γ(W.variety.X, ⊤)) G.rank)) ∪ d'.laurentChart)) d'.firstGenerators := by
    have h1 : d.laurentChart ≤ Algebra.adjoin k ((d.laurentChart : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing Γ(W.variety.X, ⊤)) G.rank)) ∪ d'.laurentChart) :=
      fun x hx => Algebra.subset_adjoin (Or.inl hx)
    have h2 : d'.laurentChart ≤ Algebra.adjoin k ((d.laurentChart : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing Γ(W.variety.X, ⊤)) G.rank)) ∪ d'.laurentChart) :=
      fun x hx => Algebra.subset_adjoin (Or.inr hx)
    have hS : Submodule.span (Algebra.adjoin k ((d.laurentChart : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing Γ(W.variety.X, ⊤)) G.rank)) ∪ d'.laurentChart))
          (_root_.Desingularization.FunctorialResolution.LaurentCharts.secondGeneratorSet C d.laurentChart) =
        Submodule.span (Algebra.adjoin k ((d.laurentChart : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing Γ(W.variety.X, ⊤)) G.rank)) ∪ d'.laurentChart))
          (_root_.Desingularization.FunctorialResolution.LaurentCharts.secondGeneratorSet C d'.laurentChart) :=
      _root_.Desingularization.FunctorialResolution.NormalizedChartPairs.span_admissibleElements_eq (A := Γ(W.variety.X, ⊤)) (ι := _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField Γ(W.variety.X, ⊤) G.rank)
        (X := fun i => (C.chartAlgebra i : Set (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField Γ(W.variety.X, ⊤) G.rank))) (G := fun i => Set.range (C.centerGenerator i))
        (_root_.Desingularization.FunctorialResolution.SquareRootChartPairs.single_zero_mem_rootChart d.boundaryEquation hE) hεε (_root_.Desingularization.FunctorialResolution.SquareRootChartPairs.single_zero_mem_rootChart d'.boundaryEquation hE') hεε' hYY hZ'
    exact (_root_.Desingularization.FunctorialResolution.NormalizedChartPairs.span_eq_span_of_le h1 hd.2.2.2.2.2.2.2.1).trans ((_root_.Desingularization.FunctorialResolution.NormalizedChartPairs.span_image2_mul_eq hS).trans (_root_.Desingularization.FunctorialResolution.NormalizedChartPairs.span_eq_span_of_le h2 hd'.2.2.2.2.2.2.2.1).symm)
  have hsp' : Submodule.span (Algebra.adjoin k ((d'.laurentChart : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing Γ(W.variety.X, ⊤)) G.rank)) ∪ d.laurentChart)) d'.firstGenerators =
      Submodule.span (Algebra.adjoin k ((d'.laurentChart : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing Γ(W.variety.X, ⊤)) G.rank)) ∪ d.laurentChart)) d.firstGenerators := by
    rw [Set.union_comm]; exact hsp.symm
  have hgi : (single d.firstDegree d.firstCoeff : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing Γ(W.variety.X, ⊤)) G.rank) * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse d.firstCoeff d.firstDegree = 1 := by
    rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse, single_mul_single, add_neg_cancel, mul_inv_cancel₀ hcn]; rfl
  have hgi' : (single d'.firstDegree d'.firstCoeff : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing Γ(W.variety.X, ⊤)) G.rank) * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse d'.firstCoeff d'.firstDegree = 1 := by
    rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse, single_mul_single, add_neg_cancel, mul_inv_cancel₀ hcn']; rfl
  obtain ⟨H, Hi, hH, hHH, hM⟩ := _root_.Desingularization.FunctorialResolution.NormalizedChartPairs.exists_normalizedBlowup_pair (_root_.Desingularization.FunctorialResolution.SquareRootChartPairs.single_zero_mem_rootChart _ hE) (_root_.Desingularization.FunctorialResolution.SquareRootChartPairs.single_zero_mem_rootChart _ hEi) hεε
    (_root_.Desingularization.FunctorialResolution.SquareRootChartPairs.single_zero_mem_rootChart _ hEi') hYY hYY' hg hgi hg' hgi' hsp
  obtain ⟨H', Hi', hH', hHH', hM'⟩ := _root_.Desingularization.FunctorialResolution.NormalizedChartPairs.exists_normalizedBlowup_pair (_root_.Desingularization.FunctorialResolution.SquareRootChartPairs.single_zero_mem_rootChart _ hE') (_root_.Desingularization.FunctorialResolution.SquareRootChartPairs.single_zero_mem_rootChart _ hEi') hεε'
    (_root_.Desingularization.FunctorialResolution.SquareRootChartPairs.single_zero_mem_rootChart _ hEi) hYY' hYY hg' hgi' hg hgi hsp'
  have hJ : ∀ S : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing Γ(W.variety.X, ⊤)) G.rank), _root_.Desingularization.FunctorialResolution.LaurentCharts.thirdGeneratorSet C S = _root_.Desingularization.FunctorialResolution.NormalizedChartPairs.admissibleElements Γ(W.variety.X, ⊤) (_root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField Γ(W.variety.X, ⊤) G.rank)
      (fun p : (Σ i, Fin (C.centerCount i)) => (C.secondChartAlgebra p.1 p.2 : Set (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField Γ(W.variety.X, ⊤) G.rank)))
      (fun p => Set.range (C.jetGenerator p.1 p.2)) S := fun S =>
    Set.ext fun x => and_congr_right fun _ => ⟨fun h p => h p.1 p.2, fun h i l => h ⟨i, l⟩⟩
  have hM2 : Algebra.adjoin k ((_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedGradedBlowup d.laurentChart d.firstGenerators d.firstCoeff d.firstDegree : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing Γ(W.variety.X, ⊤)) G.rank)) ∪
      _root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedGradedBlowup d'.laurentChart d'.firstGenerators d'.firstCoeff d'.firstDegree) =
      Algebra.adjoin k ((_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedGradedBlowup d.laurentChart d.firstGenerators d.firstCoeff d.firstDegree : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing Γ(W.variety.X, ⊤)) G.rank)) ∪ {Hi}) := hM
  have hM2' : Algebra.adjoin k ((_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedGradedBlowup d.laurentChart d.firstGenerators d.firstCoeff d.firstDegree : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing Γ(W.variety.X, ⊤)) G.rank)) ∪
      _root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedGradedBlowup d'.laurentChart d'.firstGenerators d'.firstCoeff d'.firstDegree) =
      Algebra.adjoin k ((_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedGradedBlowup d'.laurentChart d'.firstGenerators d'.firstCoeff d'.firstDegree : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing Γ(W.variety.X, ⊤)) G.rank)) ∪ {Hi'}) := by
    rw [Set.union_comm]; exact hM'
  refine ⟨hsp, ?_⟩
  have h1 : _root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedGradedBlowup d.laurentChart d.firstGenerators d.firstCoeff d.firstDegree ≤ Algebra.adjoin k ((_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedGradedBlowup d.laurentChart d.firstGenerators d.firstCoeff d.firstDegree :
      Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing Γ(W.variety.X, ⊤)) G.rank)) ∪ _root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedGradedBlowup d'.laurentChart d'.firstGenerators d'.firstCoeff d'.firstDegree) :=
    fun x hx => Algebra.subset_adjoin (Or.inl hx)
  have h2 : _root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedGradedBlowup d'.laurentChart d'.firstGenerators d'.firstCoeff d'.firstDegree ≤ Algebra.adjoin k ((_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedGradedBlowup d.laurentChart d.firstGenerators d.firstCoeff d.firstDegree :
      Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing Γ(W.variety.X, ⊤)) G.rank)) ∪ _root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedGradedBlowup d'.laurentChart d'.firstGenerators d'.firstCoeff d'.firstDegree) :=
    fun x hx => Algebra.subset_adjoin (Or.inr hx)
  have hJS : Submodule.span (Algebra.adjoin k ((_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedGradedBlowup d.laurentChart d.firstGenerators d.firstCoeff d.firstDegree :
        Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing Γ(W.variety.X, ⊤)) G.rank)) ∪ _root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedGradedBlowup d'.laurentChart d'.firstGenerators d'.firstCoeff d'.firstDegree))
        (_root_.Desingularization.FunctorialResolution.LaurentCharts.thirdGeneratorSet C (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedGradedBlowup d.laurentChart d.firstGenerators d.firstCoeff d.firstDegree)) =
      Submodule.span (Algebra.adjoin k ((_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedGradedBlowup d.laurentChart d.firstGenerators d.firstCoeff d.firstDegree :
        Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing Γ(W.variety.X, ⊤)) G.rank)) ∪ _root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedGradedBlowup d'.laurentChart d'.firstGenerators d'.firstCoeff d'.firstDegree))
        (_root_.Desingularization.FunctorialResolution.LaurentCharts.thirdGeneratorSet C (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedGradedBlowup d'.laurentChart d'.firstGenerators d'.firstCoeff d'.firstDegree)) := by
    rw [hJ, hJ]; exact _root_.Desingularization.FunctorialResolution.NormalizedChartPairs.span_admissibleElements_eq hH hHH hH' hHH' hM2 hM2'
  exact (_root_.Desingularization.FunctorialResolution.NormalizedChartPairs.span_eq_span_of_le h1 hd.2.2.2.2.2.2.2.2).trans ((_root_.Desingularization.FunctorialResolution.NormalizedChartPairs.span_image2_mul_eq hJS).trans (_root_.Desingularization.FunctorialResolution.NormalizedChartPairs.span_eq_span_of_le h2 hd'.2.2.2.2.2.2.2.2).symm)

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.comparable_of_pinned_charts : _root_.Desingularization.FunctorialResolution.LaurentCharts.PinnedChartDataArePaired.{u} := by
  intro k _ _ p _ _ s j R W w G
  letI := G.isDomain
  intro C _ d d' hd hd'
  exact comparable_of_pinned_charts_of_domain R W G C d d' hd hd'

end

end Desingularization.FunctorialResolution.LaurentCharts.AdmissiblePairs
