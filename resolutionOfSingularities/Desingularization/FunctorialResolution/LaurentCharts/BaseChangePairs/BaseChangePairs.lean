import Desingularization.FunctorialResolution.FiberPointConstruction.ChainData
import Desingularization.FunctorialResolution.GoodSetups.Definitions
import Desingularization.FunctorialResolution.GradedLaurentCharts.ChainData
import Desingularization.FunctorialResolution.GradedLaurentCharts.ChartChains
import Desingularization.FunctorialResolution.GradedLaurentCharts.IteratedInversionData
import Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebraGradings
import Desingularization.FunctorialResolution.LaurentCharts.BaseChangeOverlaps.BaseChangeOverlaps
import Desingularization.FunctorialResolution.LaurentCharts.ChainSettings
import Desingularization.FunctorialResolution.LaurentCharts.ChartConstruction.ChartConstruction
import Desingularization.FunctorialResolution.LaurentCharts.Definitions
import Desingularization.FunctorialResolution.LaurentCharts.FlatBaseChange.BaseChangeOfCharts
import Desingularization.FunctorialResolution.LaurentCharts.LocalizationIntegrality.OverlapsOfCharts
import Desingularization.FunctorialResolution.LaurentCharts.LocalizationIntegrality.WeightZeroElements
import Desingularization.FunctorialResolution.LaurentCharts.UniformizerTransfer.PrincipalOverlaps
import Desingularization.FunctorialResolution.LaurentCharts.UniformizerTransfer.SpanPushforward
import Desingularization.FunctorialResolution.LaurentIntegralClosure.BaseChangeOfWeightZeroParts
import Desingularization.FunctorialResolution.NormalizedReesAlgebra.Definitions
import Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule.PrincipalizationInputs
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
namespace Desingularization.FunctorialResolution.LaurentCharts.BaseChangePairs.BaseChangePairs
universe u

section

open AlgebraicGeometry CategoryTheory

attribute [local instance] _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.algebraFunctionField

variable {k : Type u} [Field k] {s j : ℕ}

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.BaseChangePairs.algebraMap_mem_chart {A K : Type u} [CommRing A] [Field K] [Algebra A K] [Algebra k K] {r : ℕ}
    (d : _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartConstruction.ChartDatum K k r) (hA : ∀ x : A, algebraMap A K x ∈ d.baseAlgebra) (x : A) :
    (AddMonoidAlgebra.single 0 (algebraMap A K x) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ d.chart := by
  have hY : (AddMonoidAlgebra.single 0 (algebraMap A K x) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ d.laurentChart :=
    _root_.Desingularization.FunctorialResolution.LaurentCharts.LocalizationIntegrality.mem_normalizedLaurentChart_of_mem_adjoinLaurentChart (Algebra.subset_adjoin (Or.inl (Or.inl (Or.inl ⟨_, hA x, rfl⟩))))
  have hW : (AddMonoidAlgebra.single 0 (algebraMap A K x) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ d.blowupChart :=
    _root_.Desingularization.FunctorialResolution.LaurentCharts.LocalizationIntegrality.le_normalizedGradedBlowup _ _ _ _ (_root_.Desingularization.FunctorialResolution.LaurentCharts.LocalizationIntegrality.le_normalizedGradedBlowup _ _ _ _ hY)
  exact Algebra.subset_adjoin (Or.inl hW)

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.BaseChangePairs.chart_pair_of_base_change [PerfectField k] (p : ℕ) [Fact p.Prime] [CharP k p] (R : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule k s j) (W : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s)
    {w : W.variety.X} (G : _root_.Desingularization.FunctorialResolution.GoodSetups.GoodSetup R W w) [IsDomain Γ(W.variety.X, ⊤)]
    (C : _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ChainData Γ(W.variety.X, ⊤) (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField Γ(W.variety.X, ⊤) G.rank)) (Cn Cn' : Subalgebra Γ(W.variety.X, ⊤) (FractionRing Γ(W.variety.X, ⊤)))
    (d d' : _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartConstruction.ChartDatum (FractionRing Γ(W.variety.X, ⊤)) k G.rank) (hCd : _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartConstruction.IsConstructedChart R W G C Cn d) (hPd : _root_.Desingularization.FunctorialResolution.LaurentCharts.IsPinnedChartDatum R W G C d)
    (hCd' : _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartConstruction.IsConstructedChart R W G C Cn' d') (hPd' : _root_.Desingularization.FunctorialResolution.LaurentCharts.IsPinnedChartDatum R W G C d')
    (Y : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s) (hY : IsAffine Y.variety.X) [IsDomain Γ(Y.variety.X, ⊤)] (b₁ b₂ : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInputHom Y W)
    (φ₁ φ₂ : FractionRing Γ(W.variety.X, ⊤) →+* FractionRing Γ(Y.variety.X, ⊤))
    (h₁ : ∀ x, φ₁ (algebraMap _ (FractionRing Γ(W.variety.X, ⊤)) x) = algebraMap _ _ (b₁.morphism.appTop.hom x))
    (h₂ : ∀ x, φ₂ (algebraMap _ (FractionRing Γ(W.variety.X, ⊤)) x) = algebraMap _ _ (b₂.morphism.appTop.hom x))
    (a : Γ(Y.variety.X, ⊤)) (ha : a ≠ 0)
    (hspn : Submodule.span (Algebra.adjoin k ((_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart (_root_.Desingularization.FunctorialResolution.LaurentCharts.BaseChangeOverlaps.adjoinImageWithInverse φ₁ a d.baseAlgebra) (fun D => φ₁ (d.boundaryEquation D)) :
        Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing Γ(Y.variety.X, ⊤)) G.rank)) ∪ _root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart (_root_.Desingularization.FunctorialResolution.LaurentCharts.BaseChangeOverlaps.adjoinImageWithInverse φ₂ a d'.baseAlgebra) (fun D => φ₂ (d'.boundaryEquation D))))
        (AddMonoidAlgebra.mapRingHom (Fin G.rank → ℤ) φ₁ '' d.firstGenerators) =
      Submodule.span (Algebra.adjoin k ((_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart (_root_.Desingularization.FunctorialResolution.LaurentCharts.BaseChangeOverlaps.adjoinImageWithInverse φ₁ a d.baseAlgebra) (fun D => φ₁ (d.boundaryEquation D)) :
        Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing Γ(Y.variety.X, ⊤)) G.rank)) ∪ _root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart (_root_.Desingularization.FunctorialResolution.LaurentCharts.BaseChangeOverlaps.adjoinImageWithInverse φ₂ a d'.baseAlgebra) (fun D => φ₂ (d'.boundaryEquation D))))
        (AddMonoidAlgebra.mapRingHom (Fin G.rank → ℤ) φ₂ '' d'.firstGenerators))
    (hspJ : Submodule.span (Algebra.adjoin k ((_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedGradedBlowup (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart (_root_.Desingularization.FunctorialResolution.LaurentCharts.BaseChangeOverlaps.adjoinImageWithInverse φ₁ a d.baseAlgebra) (fun D => φ₁ (d.boundaryEquation D)))
          (AddMonoidAlgebra.mapRingHom (Fin G.rank → ℤ) φ₁ '' d.firstGenerators) (φ₁ d.firstCoeff) d.firstDegree :
        Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing Γ(Y.variety.X, ⊤)) G.rank)) ∪ _root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedGradedBlowup (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart (_root_.Desingularization.FunctorialResolution.LaurentCharts.BaseChangeOverlaps.adjoinImageWithInverse φ₂ a d'.baseAlgebra) (fun D => φ₂ (d'.boundaryEquation D)))
          (AddMonoidAlgebra.mapRingHom (Fin G.rank → ℤ) φ₂ '' d'.firstGenerators) (φ₂ d'.firstCoeff) d'.firstDegree))
        (AddMonoidAlgebra.mapRingHom (Fin G.rank → ℤ) φ₁ '' d.secondGenerators) =
      Submodule.span (Algebra.adjoin k ((_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedGradedBlowup (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart (_root_.Desingularization.FunctorialResolution.LaurentCharts.BaseChangeOverlaps.adjoinImageWithInverse φ₁ a d.baseAlgebra) (fun D => φ₁ (d.boundaryEquation D)))
          (AddMonoidAlgebra.mapRingHom (Fin G.rank → ℤ) φ₁ '' d.firstGenerators) (φ₁ d.firstCoeff) d.firstDegree :
        Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing Γ(Y.variety.X, ⊤)) G.rank)) ∪ _root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedGradedBlowup (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart (_root_.Desingularization.FunctorialResolution.LaurentCharts.BaseChangeOverlaps.adjoinImageWithInverse φ₂ a d'.baseAlgebra) (fun D => φ₂ (d'.boundaryEquation D)))
          (AddMonoidAlgebra.mapRingHom (Fin G.rank → ℤ) φ₂ '' d'.firstGenerators) (φ₂ d'.firstCoeff) d'.firstDegree))
        (AddMonoidAlgebra.mapRingHom (Fin G.rank → ℤ) φ₂ '' d'.secondGenerators)) :
    _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartConstruction.BaseChangePairCompatible W Y φ₁ φ₂ a d d' := by
  haveI := G.isAffine
  haveI := hY
  have hc := _root_.Desingularization.FunctorialResolution.LaurentCharts.BaseChangeOverlaps.canonical_ideals_eq p R W G Y hY b₁ b₂
  have hcs : G.baseIdeal.map b₂.morphism.appTop.hom = G.baseIdeal.map b₁.morphism.appTop.hom ∧
      G.chartIdeal.map b₂.morphism.appTop.hom = G.chartIdeal.map b₁.morphism.appTop.hom ∧
      (∀ D, (G.componentIdeal D).map b₂.morphism.appTop.hom = (G.componentIdeal D).map b₁.morphism.appTop.hom) ∧
      (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.singularLocusIdeal R W).map b₂.morphism.appTop.hom = (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.singularLocusIdeal R W).map b₁.morphism.appTop.hom :=
    ⟨hc.1.symm, hc.2.1.symm, fun D => (hc.2.2.1 D).symm, hc.2.2.2.symm⟩
  obtain ⟨_, _, _, _, _, hA, hh0, hhW, -⟩ := hCd.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  obtain ⟨_, _, _, _, _, hA', hh0', hhW', -⟩ := hCd'.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hπ := hCd.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hπ' := hCd'.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hl0 := hCd.2.2.1
  have hl0' := hCd'.2.2.1
  have ov₁ := _root_.Desingularization.FunctorialResolution.LaurentCharts.BaseChangeOverlaps.overlap_side R W G Y b₁ b₂ φ₁ φ₂ h₁ h₂ hc a ha d.baseAlgebra d'.baseAlgebra d.boundaryEquation d'.boundaryEquation hPd.1 hPd'.1 hA'
  have ov₂ := _root_.Desingularization.FunctorialResolution.LaurentCharts.BaseChangeOverlaps.overlap_side R W G Y b₂ b₁ φ₂ φ₁ h₂ h₁ hcs a ha d'.baseAlgebra d.baseAlgebra d'.boundaryEquation d.boundaryEquation hPd'.1 hPd.1 hA
  obtain ⟨c', ci', hc'O, hc'ci, hOO'⟩ := ov₁.1
  obtain ⟨c, ci, hcO, hcci, hOO⟩ := ov₂.1
  have hll : ∀ D, φ₁ (d.boundaryEquation D) / φ₂ (d'.boundaryEquation D) ∈ Algebra.adjoin k ((_root_.Desingularization.FunctorialResolution.LaurentCharts.BaseChangeOverlaps.adjoinImageWithInverse φ₁ a d.baseAlgebra : Set (FractionRing Γ(Y.variety.X, ⊤))) ∪
      _root_.Desingularization.FunctorialResolution.LaurentCharts.BaseChangeOverlaps.adjoinImageWithInverse φ₂ a d'.baseAlgebra) ∧ φ₂ (d'.boundaryEquation D) / φ₁ (d.boundaryEquation D) ∈ Algebra.adjoin k ((_root_.Desingularization.FunctorialResolution.LaurentCharts.BaseChangeOverlaps.adjoinImageWithInverse φ₁ a d.baseAlgebra : Set (FractionRing Γ(Y.variety.X, ⊤))) ∪
      _root_.Desingularization.FunctorialResolution.LaurentCharts.BaseChangeOverlaps.adjoinImageWithInverse φ₂ a d'.baseAlgebra) := ov₁.2
  have hl₁ : ∀ D, φ₁ (d.boundaryEquation D) ≠ 0 := fun D => (map_ne_zero φ₁).mpr (hl0 D)
  have hl₂ : ∀ D, φ₂ (d'.boundaryEquation D) ≠ 0 := fun D => (map_ne_zero φ₂).mpr (hl0' D)
  have hgn : (AddMonoidAlgebra.single d.firstDegree (φ₁ d.firstCoeff) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing Γ(Y.variety.X, ⊤)) G.rank) ∈
      AddMonoidAlgebra.mapRingHom (Fin G.rank → ℤ) φ₁ '' d.firstGenerators :=
    ⟨_, hPd.2.2.1, AddMonoidAlgebra.mapRingHom_single _ _ _⟩
  have hgn' : (AddMonoidAlgebra.single d'.firstDegree (φ₂ d'.firstCoeff) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing Γ(Y.variety.X, ⊤)) G.rank) ∈
      AddMonoidAlgebra.mapRingHom (Fin G.rank → ℤ) φ₂ '' d'.firstGenerators :=
    ⟨_, hPd'.2.2.1, AddMonoidAlgebra.mapRingHom_single _ _ _⟩
  have hgJ : (AddMonoidAlgebra.single d.secondDegree (φ₁ d.secondCoeff) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing Γ(Y.variety.X, ⊤)) G.rank) ∈
      AddMonoidAlgebra.mapRingHom (Fin G.rank → ℤ) φ₁ '' d.secondGenerators :=
    ⟨_, hPd.2.2.2.2.2.1, AddMonoidAlgebra.mapRingHom_single _ _ _⟩
  have hgJ' : (AddMonoidAlgebra.single d'.secondDegree (φ₂ d'.secondCoeff) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing Γ(Y.variety.X, ⊤)) G.rank) ∈
      AddMonoidAlgebra.mapRingHom (Fin G.rank → ℤ) φ₂ '' d'.secondGenerators :=
    ⟨_, hPd'.2.2.2.2.2.1, AddMonoidAlgebra.mapRingHom_single _ _ _⟩
  have hcn : φ₁ d.firstCoeff ≠ 0 := (map_ne_zero φ₁).mpr hPd.2.1
  have hcn' : φ₂ d'.firstCoeff ≠ 0 := (map_ne_zero φ₂).mpr hPd'.2.1
  have hcJ : φ₁ d.secondCoeff ≠ 0 := (map_ne_zero φ₁).mpr hPd.2.2.2.2.1
  have hcJ' : φ₂ d'.secondCoeff ≠ 0 := (map_ne_zero φ₂).mpr hPd'.2.2.2.2.1
  have hov := _root_.Desingularization.FunctorialResolution.LaurentCharts.LocalizationIntegrality.isDegreeZeroLocalizationOverlap_iteratedNormalizedBlowupChart hl₁ hl₂ hcO hcci hc'O hc'ci hOO hOO' hll hcn hcn' hgn hgn' hspn hcJ hcJ' hgJ hgJ' hspJ
  have hbc₁ := _root_.Desingularization.FunctorialResolution.LaurentCharts.FlatBaseChange.baseChange_iteratedNormalizedBlowupChart k s W Y b₁ φ₁ h₁ a ha G.rank d.baseAlgebra hA d.boundaryEquation d.firstGenerators d.firstCoeff d.firstDegree d.secondGenerators d.secondCoeff d.secondDegree
  have hbc₂ := _root_.Desingularization.FunctorialResolution.LaurentCharts.FlatBaseChange.baseChange_iteratedNormalizedBlowupChart k s W Y b₂ φ₂ h₂ a ha G.rank d'.baseAlgebra hA' d'.boundaryEquation d'.firstGenerators d'.firstCoeff d'.firstDegree d'.secondGenerators d'.secondCoeff d'.secondDegree
  have hgoW : _root_.Desingularization.FunctorialResolution.LaurentCharts.LocalizationIntegrality.IsDegreeZeroLocalizationOverlap (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ₁ (_root_.Desingularization.FunctorialResolution.LaurentCharts.BaseChangeOverlaps.baseWithInverse Y a) d.blowupChart) (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ₂ (_root_.Desingularization.FunctorialResolution.LaurentCharts.BaseChangeOverlaps.baseWithInverse Y a) d'.blowupChart) := by
    rw [show d.blowupChart = _root_.Desingularization.FunctorialResolution.LaurentCharts.iteratedNormalizedBlowupChart d.baseAlgebra d.boundaryEquation d.firstGenerators d.firstCoeff d.firstDegree d.secondGenerators d.secondCoeff d.secondDegree from rfl,
      show d'.blowupChart = _root_.Desingularization.FunctorialResolution.LaurentCharts.iteratedNormalizedBlowupChart d'.baseAlgebra d'.boundaryEquation d'.firstGenerators d'.firstCoeff d'.firstDegree d'.secondGenerators d'.secondCoeff d'.secondDegree from rfl, hbc₁, hbc₂]
    exact hov.1
  have hgoW' : _root_.Desingularization.FunctorialResolution.LaurentCharts.LocalizationIntegrality.IsDegreeZeroLocalizationOverlap (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ₂ (_root_.Desingularization.FunctorialResolution.LaurentCharts.BaseChangeOverlaps.baseWithInverse Y a) d'.blowupChart) (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ₁ (_root_.Desingularization.FunctorialResolution.LaurentCharts.BaseChangeOverlaps.baseWithInverse Y a) d.blowupChart) := by
    rw [show d.blowupChart = _root_.Desingularization.FunctorialResolution.LaurentCharts.iteratedNormalizedBlowupChart d.baseAlgebra d.boundaryEquation d.firstGenerators d.firstCoeff d.firstDegree d.secondGenerators d.secondCoeff d.secondDegree from rfl,
      show d'.blowupChart = _root_.Desingularization.FunctorialResolution.LaurentCharts.iteratedNormalizedBlowupChart d'.baseAlgebra d'.boundaryEquation d'.firstGenerators d'.firstCoeff d'.firstDegree d'.secondGenerators d'.secondCoeff d'.secondDegree from rfl, hbc₁, hbc₂]
    exact hov.2.1
  have hbo₁ : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ₁ (_root_.Desingularization.FunctorialResolution.LaurentCharts.BaseChangeOverlaps.baseWithInverse Y a) d.chart = _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.piInverted (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ₁ (_root_.Desingularization.FunctorialResolution.LaurentCharts.BaseChangeOverlaps.baseWithInverse Y a) d.blowupChart) (φ₁ d.localizingElement) 0 :=
    _root_.Desingularization.FunctorialResolution.LaurentCharts.UniformizerTransfer.baseChange_offDegreeZero φ₁ _ (fun c => Or.inl ⟨_, (h₁ _).symm⟩) d.blowupChart d.localizingElement
  have hbo₂ : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ₂ (_root_.Desingularization.FunctorialResolution.LaurentCharts.BaseChangeOverlaps.baseWithInverse Y a) d'.chart = _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.piInverted (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ₂ (_root_.Desingularization.FunctorialResolution.LaurentCharts.BaseChangeOverlaps.baseWithInverse Y a) d'.blowupChart) (φ₂ d'.localizingElement) 0 :=
    _root_.Desingularization.FunctorialResolution.LaurentCharts.UniformizerTransfer.baseChange_offDegreeZero φ₂ _ (fun c => Or.inl ⟨_, (h₂ _).symm⟩) d'.blowupChart d'.localizingElement
  have hv₁ : (AddMonoidAlgebra.single 0 (φ₁ d.localizingElement) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing Γ(Y.variety.X, ⊤)) G.rank) ∈
      _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ₁ (_root_.Desingularization.FunctorialResolution.LaurentCharts.BaseChangeOverlaps.baseWithInverse Y a) d.blowupChart := by
    have := _root_.Desingularization.FunctorialResolution.LaurentIntegralClosure.mapRingHom_mem_baseChangeChart φ₁ (_root_.Desingularization.FunctorialResolution.LaurentCharts.BaseChangeOverlaps.baseWithInverse Y a) d.blowupChart hhW
    rwa [AddMonoidAlgebra.mapRingHom_single] at this
  have hv₂ : (AddMonoidAlgebra.single 0 (φ₂ d'.localizingElement) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing Γ(Y.variety.X, ⊤)) G.rank) ∈
      _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ₂ (_root_.Desingularization.FunctorialResolution.LaurentCharts.BaseChangeOverlaps.baseWithInverse Y a) d'.blowupChart := by
    have := _root_.Desingularization.FunctorialResolution.LaurentIntegralClosure.mapRingHom_mem_baseChangeChart φ₂ (_root_.Desingularization.FunctorialResolution.LaurentCharts.BaseChangeOverlaps.baseWithInverse Y a) d'.blowupChart hhW'
    rwa [AddMonoidAlgebra.mapRingHom_single] at this
  have hvw : ∀ x : FractionRing Γ(Y.variety.X, ⊤), x ≠ 0 →
      (AddMonoidAlgebra.single 0 x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing Γ(Y.variety.X, ⊤)) G.rank) * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse x 0 = 1 := by
    intro x hx
    rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse, neg_zero, AddMonoidAlgebra.single_mul_single, add_zero, mul_inv_cancel₀ hx]
    rfl
  have hgo₁₂ : _root_.Desingularization.FunctorialResolution.LaurentCharts.UniformizerTransfer.IsPrincipalOverlap (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ₁ (_root_.Desingularization.FunctorialResolution.LaurentCharts.BaseChangeOverlaps.baseWithInverse Y a) d.chart) (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ₂ (_root_.Desingularization.FunctorialResolution.LaurentCharts.BaseChangeOverlaps.baseWithInverse Y a) d'.chart) := by
    rw [hbo₁, hbo₂]
    exact _root_.Desingularization.FunctorialResolution.LaurentCharts.UniformizerTransfer.isPrincipalOverlap_adjoin_inv _ _ (_root_.Desingularization.FunctorialResolution.LaurentCharts.UniformizerTransfer.isPrincipalOverlap_of_goodOverlap hgoW) hv₁ (hvw _ ((map_ne_zero φ₁).mpr hh0)) hv₂
      (hvw _ ((map_ne_zero φ₂).mpr hh0'))
  have hgo₂₁ : _root_.Desingularization.FunctorialResolution.LaurentCharts.UniformizerTransfer.IsPrincipalOverlap (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ₂ (_root_.Desingularization.FunctorialResolution.LaurentCharts.BaseChangeOverlaps.baseWithInverse Y a) d'.chart) (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ₁ (_root_.Desingularization.FunctorialResolution.LaurentCharts.BaseChangeOverlaps.baseWithInverse Y a) d.chart) := by
    rw [hbo₁, hbo₂]
    exact _root_.Desingularization.FunctorialResolution.LaurentCharts.UniformizerTransfer.isPrincipalOverlap_adjoin_inv _ _ (_root_.Desingularization.FunctorialResolution.LaurentCharts.UniformizerTransfer.isPrincipalOverlap_of_goodOverlap hgoW') hv₂ (hvw _ ((map_ne_zero φ₂).mpr hh0')) hv₁
      (hvw _ ((map_ne_zero φ₁).mpr hh0))
  obtain ⟨hπm, hπr⟩ := hπ
  obtain ⟨hπm', hπr'⟩ := hπ'
  obtain ⟨v', hv', hvv'⟩ := _root_.Desingularization.FunctorialResolution.LaurentCharts.UniformizerTransfer.uniformizer_single W Y b₁ b₂ φ₁ φ₂ h₁ h₂ a ha d.chart d'.chart (_root_.Desingularization.FunctorialResolution.LaurentCharts.BaseChangePairs.algebraMap_mem_chart d hA) (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.singularLocusIdeal R W)
    hc.2.2.2 _ _ hπm hπr hπm' hπr' hgo₁₂
  obtain ⟨v, hv, hvv⟩ := _root_.Desingularization.FunctorialResolution.LaurentCharts.UniformizerTransfer.uniformizer_single W Y b₂ b₁ φ₂ φ₁ h₂ h₁ a ha d'.chart d.chart (_root_.Desingularization.FunctorialResolution.LaurentCharts.BaseChangePairs.algebraMap_mem_chart d' hA') (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.singularLocusIdeal R W)
    hcs.2.2.2 _ _ hπm' hπr' hπm hπr hgo₂₁
  rw [AddMonoidAlgebra.mapRingHom_single, AddMonoidAlgebra.mapRingHom_single] at hvv hvv'
  refine ⟨⟨c, ci, c', ci', hcO, hcci, hc'O, hc'ci, hOO, hOO'⟩, hll, hspn, hspJ, v, ?_, v', hv', hvv, hvv'⟩
  rw [Set.union_comm]
  exact hv

end

end Desingularization.FunctorialResolution.LaurentCharts.BaseChangePairs.BaseChangePairs
