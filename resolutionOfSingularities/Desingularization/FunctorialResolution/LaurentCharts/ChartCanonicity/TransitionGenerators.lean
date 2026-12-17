import Desingularization.FunctorialResolution.FiberPointConstruction.CanonicalChains
import Desingularization.FunctorialResolution.FiberPointConstruction.ChainData
import Desingularization.FunctorialResolution.GoodSetups.Definitions
import Desingularization.FunctorialResolution.GradedLaurentCharts.ChainData
import Desingularization.FunctorialResolution.GradedLaurentCharts.ChartChains
import Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebraGradings
import Desingularization.FunctorialResolution.LaurentCharts.BaseChangeOverlaps.BaseChangeOverlaps
import Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.AdmissibleCovers
import Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.MonomialFieldMaps
import Desingularization.FunctorialResolution.LaurentCharts.ChainSettings
import Desingularization.FunctorialResolution.LaurentCharts.ChartCanonicity.NormalizedChartBaseChange
import Desingularization.FunctorialResolution.LaurentCharts.ChartCanonicity.NormalizingGenerators
import Desingularization.FunctorialResolution.LaurentCharts.ChartConstruction.ChartConstruction
import Desingularization.FunctorialResolution.LaurentCharts.Definitions
import Desingularization.FunctorialResolution.LaurentCharts.FlatBaseChange.BaseChangeOfCharts
import Desingularization.FunctorialResolution.LaurentCharts.GeneratorTransfer.ChainSetCovers
import Desingularization.FunctorialResolution.LaurentCharts.GeneratorTransfer.TransitionPairs
import Desingularization.FunctorialResolution.LaurentCharts.GradedCharts.IntegralClosedness
import Desingularization.FunctorialResolution.LaurentCharts.LocalizationIntegrality.OverlapsOfCharts
import Desingularization.FunctorialResolution.LaurentCharts.LocalizationIntegrality.WeightZeroElements
import Desingularization.FunctorialResolution.LaurentCharts.SpanTransport.SpanTransport
import Desingularization.FunctorialResolution.LaurentIntegralClosure.BaseChangeOfNormalizedBlowups
import Desingularization.FunctorialResolution.LaurentIntegralClosure.BaseChangeOfWeightZeroParts
import Desingularization.FunctorialResolution.NormalizedReesAlgebra.Definitions
import Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule.PrincipalizationInputs
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
namespace Desingularization.FunctorialResolution.LaurentCharts.ChartCanonicity.TransitionGenerators
universe u

section

open AlgebraicGeometry CategoryTheory

attribute [local instance] _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.algebraFunctionField

variable {k : Type u} [Field k] {s j : ℕ}

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartCanonicity.transition_generators_clause (R : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule k s j) (W : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s) {w : W.variety.X} (G : _root_.Desingularization.FunctorialResolution.GoodSetups.GoodSetup R W w) [IsAffine W.variety.X]
    [IsDomain Γ(W.variety.X, ⊤)] (C : _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ChainData Γ(W.variety.X, ⊤) (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField Γ(W.variety.X, ⊤) G.rank))
    (hOK : _root_.Desingularization.FunctorialResolution.FiberPointConstruction.IsCompatibleChain (_root_.Desingularization.FunctorialResolution.FiberPointConstruction.goodSetupSubmodule G) (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.singularLocusIdeal R W) C) (d d' : _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartConstruction.ChartDatum (FractionRing Γ(W.variety.X, ⊤)) k G.rank)
    (hPd : _root_.Desingularization.FunctorialResolution.LaurentCharts.IsPinnedChartDatum R W G C d) (hPd' : _root_.Desingularization.FunctorialResolution.LaurentCharts.IsPinnedChartDatum R W G C d')
    (hA : ∀ x : Γ(W.variety.X, ⊤), algebraMap _ (FractionRing Γ(W.variety.X, ⊤)) x ∈ d.baseAlgebra)
    (hA' : ∀ x : Γ(W.variety.X, ⊤), algebraMap _ (FractionRing Γ(W.variety.X, ⊤)) x ∈ d'.baseAlgebra)
    (Y : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s) [IsAffine Y.variety.X] [IsDomain Γ(Y.variety.X, ⊤)] (b₁ b₂ : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInputHom Y W)
    (hb₁ : Function.Injective b₁.morphism.appTop.hom) (hb₂ : Function.Injective b₂.morphism.appTop.hom)
    (φ₁ φ₂ : FractionRing Γ(W.variety.X, ⊤) →+* FractionRing Γ(Y.variety.X, ⊤))
    (h₁ : ∀ x, φ₁ (algebraMap _ (FractionRing Γ(W.variety.X, ⊤)) x) = algebraMap _ _ (b₁.morphism.appTop.hom x))
    (h₂ : ∀ x, φ₂ (algebraMap _ (FractionRing Γ(W.variety.X, ⊤)) x) = algebraMap _ _ (b₂.morphism.appTop.hom x))
    (a sJ : Γ(Y.variety.X, ⊤)) (ha : a ≠ 0) (hsJ : sJ ≠ 0)
    (hsa : (algebraMap Γ(Y.variety.X, ⊤) (FractionRing Γ(Y.variety.X, ⊤)) sJ)⁻¹ ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.BaseChangeOverlaps.adjoinImageWithInverse φ₁ a d.baseAlgebra)
    (hc₁ : ∀ i l i' l', ∀ y ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.monomialFieldMap (r := G.rank) b₁.morphism.appTop.hom hb₁ '' Set.range (C.jetGenerator i l),
      sJ • y ∈ Submodule.span (Algebra.adjoin Γ(Y.variety.X, ⊤) (_root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.monomialFieldMap (r := G.rank) b₁.morphism.appTop.hom hb₁ ''
        (C.secondChartAlgebra i l : Set (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField Γ(W.variety.X, ⊤) G.rank)) ∪ _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.monomialFieldMap (r := G.rank) b₂.morphism.appTop.hom hb₂ ''
        (C.secondChartAlgebra i' l' : Set (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField Γ(W.variety.X, ⊤) G.rank)))) (_root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.monomialFieldMap (r := G.rank) b₂.morphism.appTop.hom hb₂ '' Set.range (C.jetGenerator i' l')))
    (hc₂ : ∀ i l i' l', ∀ y ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.monomialFieldMap (r := G.rank) b₂.morphism.appTop.hom hb₂ '' Set.range (C.jetGenerator i l),
      sJ • y ∈ Submodule.span (Algebra.adjoin Γ(Y.variety.X, ⊤) (_root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.monomialFieldMap (r := G.rank) b₂.morphism.appTop.hom hb₂ ''
        (C.secondChartAlgebra i l : Set (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField Γ(W.variety.X, ⊤) G.rank)) ∪ _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.monomialFieldMap (r := G.rank) b₁.morphism.appTop.hom hb₁ ''
        (C.secondChartAlgebra i' l' : Set (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField Γ(W.variety.X, ⊤) G.rank)))) (_root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.monomialFieldMap (r := G.rank) b₁.morphism.appTop.hom hb₁ '' Set.range (C.jetGenerator i' l'))) :
    Submodule.span (Algebra.adjoin k ((_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedGradedBlowup (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart (_root_.Desingularization.FunctorialResolution.LaurentCharts.BaseChangeOverlaps.adjoinImageWithInverse φ₁ a d.baseAlgebra) (fun D => φ₁ (d.boundaryEquation D)))
          (AddMonoidAlgebra.mapRingHom (Fin G.rank → ℤ) φ₁ '' d.firstGenerators) (φ₁ d.firstCoeff) d.firstDegree :
        Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing Γ(Y.variety.X, ⊤)) G.rank)) ∪ _root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedGradedBlowup (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart (_root_.Desingularization.FunctorialResolution.LaurentCharts.BaseChangeOverlaps.adjoinImageWithInverse φ₂ a d'.baseAlgebra) (fun D => φ₂ (d'.boundaryEquation D)))
          (AddMonoidAlgebra.mapRingHom (Fin G.rank → ℤ) φ₂ '' d'.firstGenerators) (φ₂ d'.firstCoeff) d'.firstDegree))
        (AddMonoidAlgebra.mapRingHom (Fin G.rank → ℤ) φ₁ '' d.secondGenerators) =
      Submodule.span (Algebra.adjoin k ((_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedGradedBlowup (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart (_root_.Desingularization.FunctorialResolution.LaurentCharts.BaseChangeOverlaps.adjoinImageWithInverse φ₁ a d.baseAlgebra) (fun D => φ₁ (d.boundaryEquation D)))
          (AddMonoidAlgebra.mapRingHom (Fin G.rank → ℤ) φ₁ '' d.firstGenerators) (φ₁ d.firstCoeff) d.firstDegree :
        Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing Γ(Y.variety.X, ⊤)) G.rank)) ∪ _root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedGradedBlowup (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart (_root_.Desingularization.FunctorialResolution.LaurentCharts.BaseChangeOverlaps.adjoinImageWithInverse φ₂ a d'.baseAlgebra) (fun D => φ₂ (d'.boundaryEquation D)))
          (AddMonoidAlgebra.mapRingHom (Fin G.rank → ℤ) φ₂ '' d'.firstGenerators) (φ₂ d'.firstCoeff) d'.firstDegree))
        (AddMonoidAlgebra.mapRingHom (Fin G.rank → ℤ) φ₂ '' d'.secondGenerators) := by
  set Ŷ := Algebra.adjoin k ((_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedGradedBlowup (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart (_root_.Desingularization.FunctorialResolution.LaurentCharts.BaseChangeOverlaps.adjoinImageWithInverse φ₁ a d.baseAlgebra) (fun D => φ₁ (d.boundaryEquation D)))
          (AddMonoidAlgebra.mapRingHom (Fin G.rank → ℤ) φ₁ '' d.firstGenerators) (φ₁ d.firstCoeff) d.firstDegree :
        Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing Γ(Y.variety.X, ⊤)) G.rank)) ∪ _root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedGradedBlowup (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart (_root_.Desingularization.FunctorialResolution.LaurentCharts.BaseChangeOverlaps.adjoinImageWithInverse φ₂ a d'.baseAlgebra) (fun D => φ₂ (d'.boundaryEquation D)))
          (AddMonoidAlgebra.mapRingHom (Fin G.rank → ℤ) φ₂ '' d'.firstGenerators) (φ₂ d'.firstCoeff) d'.firstDegree) with hŶ
  have hN₁ : ∀ x ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedGradedBlowup (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart (_root_.Desingularization.FunctorialResolution.LaurentCharts.BaseChangeOverlaps.adjoinImageWithInverse φ₁ a d.baseAlgebra) (fun D => φ₁ (d.boundaryEquation D)))
      (AddMonoidAlgebra.mapRingHom (Fin G.rank → ℤ) φ₁ '' d.firstGenerators) (φ₁ d.firstCoeff) d.firstDegree, x ∈ Ŷ :=
    fun x hx => Algebra.subset_adjoin (Or.inl hx)
  have hN₂ : ∀ x ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedGradedBlowup (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart (_root_.Desingularization.FunctorialResolution.LaurentCharts.BaseChangeOverlaps.adjoinImageWithInverse φ₂ a d'.baseAlgebra) (fun D => φ₂ (d'.boundaryEquation D)))
      (AddMonoidAlgebra.mapRingHom (Fin G.rank → ℤ) φ₂ '' d'.firstGenerators) (φ₂ d'.firstCoeff) d'.firstDegree, x ∈ Ŷ :=
    fun x hx => Algebra.subset_adjoin (Or.inr hx)
  have hBd : ∀ x : Γ(W.variety.X, ⊤), (AddMonoidAlgebra.single 0 (algebraMap _ (FractionRing Γ(W.variety.X, ⊤)) x) :
      _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing Γ(W.variety.X, ⊤)) G.rank) ∈ d.laurentChart := _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartCanonicity.algebraMap_mem_normalizedLaurentChart _ _ hA
  have hBd' : ∀ x : Γ(W.variety.X, ⊤), (AddMonoidAlgebra.single 0 (algebraMap _ (FractionRing Γ(W.variety.X, ⊤)) x) :
      _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing Γ(W.variety.X, ⊤)) G.rank) ∈ d'.laurentChart := _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartCanonicity.algebraMap_mem_normalizedLaurentChart _ _ hA'
  have hL₁ : ∀ x ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedGradedBlowup d.laurentChart d.firstGenerators d.firstCoeff d.firstDegree, AddMonoidAlgebra.mapRingHom (Fin G.rank → ℤ) φ₁ x ∈ Ŷ := by
    intro x hx
    have h := _root_.Desingularization.FunctorialResolution.LaurentIntegralClosure.mapRingHom_mem_baseChangeChart φ₁ (_root_.Desingularization.FunctorialResolution.LaurentCharts.BaseChangeOverlaps.baseWithInverse Y a) _ hx
    rw [_root_.Desingularization.FunctorialResolution.LaurentCharts.FlatBaseChange.baseChange_normalizedGradedBlowup k s W Y b₁ φ₁ h₁ a ha G.rank d.laurentChart hBd, _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartCanonicity.baseChange_normalizedLaurentChart W Y b₁ φ₁ h₁ a ha d.baseAlgebra d.boundaryEquation hA] at h
    exact hN₁ _ h
  have hL₂ : ∀ x ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedGradedBlowup d'.laurentChart d'.firstGenerators d'.firstCoeff d'.firstDegree, AddMonoidAlgebra.mapRingHom (Fin G.rank → ℤ) φ₂ x ∈ Ŷ := by
    intro x hx
    have h := _root_.Desingularization.FunctorialResolution.LaurentIntegralClosure.mapRingHom_mem_baseChangeChart φ₂ (_root_.Desingularization.FunctorialResolution.LaurentCharts.BaseChangeOverlaps.baseWithInverse Y a) _ hx
    rw [_root_.Desingularization.FunctorialResolution.LaurentCharts.FlatBaseChange.baseChange_normalizedGradedBlowup k s W Y b₂ φ₂ h₂ a ha G.rank d'.laurentChart hBd', _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartCanonicity.baseChange_normalizedLaurentChart W Y b₂ φ₂ h₂ a ha d'.baseAlgebra d'.boundaryEquation hA'] at h
    exact hN₂ _ h
  have hY₁N : ∀ x ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart (_root_.Desingularization.FunctorialResolution.LaurentCharts.BaseChangeOverlaps.adjoinImageWithInverse φ₁ a d.baseAlgebra) (fun D => φ₁ (d.boundaryEquation D)), x ∈ Ŷ :=
    fun x hx => hN₁ _ (_root_.Desingularization.FunctorialResolution.LaurentCharts.LocalizationIntegrality.le_normalizedGradedBlowup _ _ _ _ hx)
  have hB : ∀ β : Γ(Y.variety.X, ⊤), (AddMonoidAlgebra.single 0 (algebraMap _ (FractionRing Γ(Y.variety.X, ⊤)) β) :
      _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing Γ(Y.variety.X, ⊤)) G.rank) ∈ Ŷ :=
    fun β => hY₁N _ (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChartCanonicity.algebraMap_mem_normalizedLaurentChart (A := Γ(Y.variety.X, ⊤)) (_root_.Desingularization.FunctorialResolution.LaurentCharts.BaseChangeOverlaps.adjoinImageWithInverse φ₁ a d.baseAlgebra) (fun D => φ₁ (d.boundaryEquation D))
      (fun x => Algebra.subset_adjoin (Or.inr (Or.inl ⟨x, rfl⟩))) β)
  have hsŶ : (AddMonoidAlgebra.single 0 (algebraMap Γ(Y.variety.X, ⊤) (FractionRing Γ(Y.variety.X, ⊤)) sJ)⁻¹ :
      _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing Γ(Y.variety.X, ⊤)) G.rank) ∈ Ŷ :=
    hY₁N _ (_root_.Desingularization.FunctorialResolution.LaurentCharts.LocalizationIntegrality.mem_normalizedLaurentChart_of_mem_adjoinLaurentChart (Algebra.subset_adjoin (Or.inl (Or.inl (Or.inl ⟨_, hsa, rfl⟩)))))
  have hcc : ∀ i, C.chartGenerator i ≠ 0 := fun i => (hOK.2.1 i).ne_zero
  obtain ⟨-, Gc, av, hG0, -, ha', hc', hsum⟩ := _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.exists_chart_cover_of_admissible R W G C hOK.1 d.baseAlgebra d.boundaryEquation hPd.1
  obtain ⟨-, Gc', av', hG0', -, ha'', hc'', hsum'⟩ := _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.exists_chart_cover_of_admissible R W G C hOK.1 d'.baseAlgebra d'.boundaryEquation hPd'.1
  have hcov := _root_.Desingularization.FunctorialResolution.LaurentCharts.GeneratorTransfer.covers_chainSets C hcc d.laurentChart (_root_.Desingularization.FunctorialResolution.LaurentCharts.GradedCharts.integrallyClosedIn_integralClosure _) hBd Gc av hG0 ha' hc' hsum
  have hcov' := _root_.Desingularization.FunctorialResolution.LaurentCharts.GeneratorTransfer.covers_chainSets C hcc d'.laurentChart (_root_.Desingularization.FunctorialResolution.LaurentCharts.GradedCharts.integrallyClosedIn_integralClosure _) hBd' Gc' av' hG0' ha'' hc'' hsum'
  have hT₁ := _root_.Desingularization.FunctorialResolution.LaurentCharts.GeneratorTransfer.transition_transfer_pairs (_root_.Desingularization.FunctorialResolution.FiberPointConstruction.goodSetupSubmodule G) (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.singularLocusIdeal R W) C hOK b₁.morphism.appTop.hom b₂.morphism.appTop.hom hb₁ hb₂ φ₁ φ₂ h₁ h₂ d.laurentChart d'.laurentChart
    hBd hBd' hcov hcov' d.firstGenerators d'.firstGenerators d.firstCoeff d'.firstCoeff d.firstDegree d'.firstDegree hPd.2.1 hPd'.2.1 hPd.2.2.1 hPd'.2.2.1
    hPd.2.2.2.2.2.2.2.1 hPd'.2.2.2.2.2.2.2.1 sJ hsJ hc₁ Ŷ hB hL₁ hL₂ hsŶ
  have hT₂ := _root_.Desingularization.FunctorialResolution.LaurentCharts.GeneratorTransfer.transition_transfer_pairs (_root_.Desingularization.FunctorialResolution.FiberPointConstruction.goodSetupSubmodule G) (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.singularLocusIdeal R W) C hOK b₂.morphism.appTop.hom b₁.morphism.appTop.hom hb₂ hb₁ φ₂ φ₁ h₂ h₁ d'.laurentChart d.laurentChart
    hBd' hBd hcov' hcov d'.firstGenerators d.firstGenerators d'.firstCoeff d.firstCoeff d'.firstDegree d.firstDegree hPd'.2.1 hPd.2.1 hPd'.2.2.1 hPd.2.2.1
    hPd'.2.2.2.2.2.2.2.1 hPd.2.2.2.2.2.2.2.1 sJ hsJ hc₂ Ŷ hB hL₂ hL₁ hsŶ
  exact le_antisymm
    (Submodule.span_le.mpr (_root_.Desingularization.FunctorialResolution.LaurentCharts.SpanTransport.image_subset_span_of_span_eq_products _ _ Ŷ _ _ hL₁ hL₂ _ _ d.secondGenerators d'.secondGenerators hPd.2.2.2.2.2.2.2.2
      hPd'.2.2.2.2.2.2.2.2 hT₁))
    (Submodule.span_le.mpr (_root_.Desingularization.FunctorialResolution.LaurentCharts.SpanTransport.image_subset_span_of_span_eq_products _ _ Ŷ _ _ hL₂ hL₁ _ _ d'.secondGenerators d.secondGenerators hPd'.2.2.2.2.2.2.2.2
      hPd.2.2.2.2.2.2.2.2 hT₂))

end

end Desingularization.FunctorialResolution.LaurentCharts.ChartCanonicity.TransitionGenerators
