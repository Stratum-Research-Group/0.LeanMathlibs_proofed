import Desingularization.FunctorialResolution.FiberPointConstruction.CanonicalChains
import Desingularization.FunctorialResolution.FiberPointConstruction.ChainData
import Desingularization.FunctorialResolution.GoodSetups.Definitions
import Desingularization.FunctorialResolution.GradedLaurentCharts.ChainData
import Desingularization.FunctorialResolution.GradedLaurentCharts.ChartChains
import Desingularization.FunctorialResolution.GradedLaurentCharts.DegreeZeroParts
import Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebraGradings
import Desingularization.FunctorialResolution.GradedLaurentCharts.NormalizedBlowupQuotient.TauTwist
import Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.Components
import Desingularization.FunctorialResolution.LaurentCharts.ArcsToLaurentData
import Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.AdmissibleCovers
import Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.MonomialFieldMaps
import Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.PrimeLocalMembership
import Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.SecondChartDescent
import Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.SecondChartPieces
import Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.SecondGeneratorTransfer
import Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.ThirdChartScaling
import Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.ThirdChartSpans
import Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.ThirdGeneratorComponents
import Desingularization.FunctorialResolution.LaurentCharts.ChainSettings
import Desingularization.FunctorialResolution.LaurentCharts.ChartSandwich.ChartSandwich
import Desingularization.FunctorialResolution.LaurentCharts.Definitions
import Desingularization.FunctorialResolution.LaurentCharts.FlatBaseChange.BaseChangeOfCharts
import Desingularization.FunctorialResolution.LaurentCharts.FlatBaseChange.BaseChangeOfIntegralClosure
import Desingularization.FunctorialResolution.LaurentCharts.GeneratorTransfer.CommonDenominators
import Desingularization.FunctorialResolution.LaurentCharts.GeneratorTransfer.LinkedTransitions
import Desingularization.FunctorialResolution.LaurentCharts.GradedCharts.GradedSubalgebras
import Desingularization.FunctorialResolution.LaurentCharts.GradedCharts.IntegralClosedness
import Desingularization.FunctorialResolution.LaurentCharts.NormalizedLaurentCharts
import Desingularization.FunctorialResolution.NormalizedReesAlgebra.Definitions
import Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule.PrincipalizationInputs
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
namespace Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.ThirdChartPieces
universe u

section

open AlgebraicGeometry AddMonoidAlgebra

section

attribute [local instance] _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.algebraFunctionField

variable {k : Type u} [Field k] {s j : ℕ}

set_option maxHeartbeats 800000 in
theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.thirdChart_spans_agree_at_piece [PerfectField k] (p : ℕ) [Fact p.Prime] [CharP k p] (R : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule k s j) (W : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s)
    {w : W.variety.X} (G : _root_.Desingularization.FunctorialResolution.GoodSetups.GoodSetup R W w) [IsDomain Γ(W.variety.X, ⊤)]
    (C : _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ChainData Γ(W.variety.X, ⊤) (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField Γ(W.variety.X, ⊤) G.rank)) (hOK : _root_.Desingularization.FunctorialResolution.FiberPointConstruction.IsCompatibleChain (_root_.Desingularization.FunctorialResolution.FiberPointConstruction.goodSetupSubmodule G) (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.singularLocusIdeal R W) C)
    (hH : _root_.Desingularization.FunctorialResolution.LaurentCharts.IsHomogeneousChain C)
    (Y : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s) (hY : IsAffine Y.variety.X) [IsDomain Γ(Y.variety.X, ⊤)] (P : Ideal Γ(Y.variety.X, ⊤)) [P.IsPrime]
    (b₁ b₂ : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInputHom Y W) (φ₁ φ₂ : FractionRing Γ(W.variety.X, ⊤) →+* FractionRing Γ(Y.variety.X, ⊤))
    (hφ₁ : ∀ x, φ₁ (algebraMap _ (FractionRing Γ(W.variety.X, ⊤)) x) = algebraMap _ _ (b₁.morphism.appTop.hom x))
    (hφ₂ : ∀ x, φ₂ (algebraMap _ (FractionRing Γ(W.variety.X, ⊤)) x) = algebraMap _ _ (b₂.morphism.appTop.hom x))
    (hNn : _root_.Desingularization.FunctorialResolution.FiberPointConstruction.CenterGeneratorsAgreeNear C P (_root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.monomialFieldMap (r := G.rank) b₁.morphism.appTop.hom (_root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.injective_of_fractionRing_map _ φ₁ hφ₁))
      (_root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.monomialFieldMap (r := G.rank) b₂.morphism.appTop.hom (_root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.injective_of_fractionRing_map _ φ₂ hφ₂)))
    (hJJ : _root_.Desingularization.FunctorialResolution.FiberPointConstruction.JetGeneratorsAgreeNear C P (_root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.monomialFieldMap (r := G.rank) b₁.morphism.appTop.hom (_root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.injective_of_fractionRing_map _ φ₁ hφ₁))
      (_root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.monomialFieldMap (r := G.rank) b₂.morphism.appTop.hom (_root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.injective_of_fractionRing_map _ φ₂ hφ₂)))
    (C3 C3' : Subalgebra Γ(W.variety.X, ⊤) (FractionRing Γ(W.variety.X, ⊤))) (L L' : List (FractionRing Γ(W.variety.X, ⊤)))
    (O O' : Subalgebra k (FractionRing Γ(W.variety.X, ⊤))) (l l' : Fin G.rank → FractionRing Γ(W.variety.X, ⊤))
    (Gn Gn' : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing Γ(W.variety.X, ⊤)) G.rank)) (cn cn' : FractionRing Γ(W.variety.X, ⊤))
    (nn nn' : Fin G.rank → ℤ) (hD : _root_.Desingularization.FunctorialResolution.LaurentCharts.IsThirdChartDatum R W G C C3 O l Gn cn nn) (hD' : _root_.Desingularization.FunctorialResolution.LaurentCharts.IsThirdChartDatum R W G C C3' O' l' Gn' cn' nn')
    (h h' : FractionRing Γ(W.variety.X, ⊤)) (hh3 : h ∈ C3) (hh3' : h' ∈ C3')
    (hsp : (Submodule.span (Algebra.adjoin Γ(W.variety.X, ⊤) ((C3 : Set (FractionRing Γ(W.variety.X, ⊤))) ∪ {h⁻¹}))
      {g | g ∈ L} : Set (FractionRing Γ(W.variety.X, ⊤))) =
      _root_.Desingularization.FunctorialResolution.LaurentCharts.degreeZeroSquareSpan (_root_.Desingularization.FunctorialResolution.LaurentCharts.adjoinInverseConstant (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedGradedBlowup (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l) Gn cn nn) h) (_root_.Desingularization.FunctorialResolution.LaurentCharts.thirdGeneratorSet C (_root_.Desingularization.FunctorialResolution.LaurentCharts.adjoinInverseConstant (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedGradedBlowup (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l) Gn cn nn) h)))
    (hsp' : (Submodule.span (Algebra.adjoin Γ(W.variety.X, ⊤) ((C3' : Set (FractionRing Γ(W.variety.X, ⊤))) ∪ {h'⁻¹}))
      {g | g ∈ L'} : Set (FractionRing Γ(W.variety.X, ⊤))) =
      _root_.Desingularization.FunctorialResolution.LaurentCharts.degreeZeroSquareSpan (_root_.Desingularization.FunctorialResolution.LaurentCharts.adjoinInverseConstant (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedGradedBlowup (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O' l') Gn' cn' nn') h') (_root_.Desingularization.FunctorialResolution.LaurentCharts.thirdGeneratorSet C (_root_.Desingularization.FunctorialResolution.LaurentCharts.adjoinInverseConstant (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedGradedBlowup (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O' l') Gn' cn' nn') h')))
    (Q : Ideal (Algebra.adjoin Γ(Y.variety.X, ⊤) ((φ₁ '' (C3 : Set (FractionRing Γ(W.variety.X, ⊤)))) ∪
      φ₂ '' (C3' : Set (FractionRing Γ(W.variety.X, ⊤)))))) [hQ : Q.IsPrime]
    (hQP : Q.comap (algebraMap Γ(Y.variety.X, ⊤) _) ≤ P)
    (hhT : φ₁ h * φ₂ h' ∈ Algebra.adjoin Γ(Y.variety.X, ⊤) ((φ₁ '' (C3 : Set (FractionRing Γ(W.variety.X, ⊤)))) ∪
      φ₂ '' (C3' : Set (FractionRing Γ(W.variety.X, ⊤)))))
    (hhQ : (⟨_, hhT⟩ : Algebra.adjoin Γ(Y.variety.X, ⊤) ((φ₁ '' (C3 : Set (FractionRing Γ(W.variety.X, ⊤)))) ∪
      φ₂ '' (C3' : Set (FractionRing Γ(W.variety.X, ⊤))))) ∉ Q)
    (g : FractionRing Γ(W.variety.X, ⊤)) (hg : g ∈ L) :
    ∃ m : Algebra.adjoin Γ(Y.variety.X, ⊤) ((φ₁ '' (C3 : Set (FractionRing Γ(W.variety.X, ⊤)))) ∪
      φ₂ '' (C3' : Set (FractionRing Γ(W.variety.X, ⊤)))), m ∉ Q ∧
      m • φ₁ g ∈ Submodule.span (Algebra.adjoin Γ(Y.variety.X, ⊤) ((φ₁ '' (C3 : Set (FractionRing Γ(W.variety.X, ⊤)))) ∪
        φ₂ '' (C3' : Set (FractionRing Γ(W.variety.X, ⊤))))) (φ₂ '' {g | g ∈ L'}) := by
  classical
  haveI : IsAffine W.variety.X := G.isAffine
  haveI : IsAffine Y.variety.X := hY
  have hb₁ := _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.injective_of_fractionRing_map _ φ₁ hφ₁
  have hb₂ := _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.injective_of_fractionRing_map _ φ₂ hφ₂
  have hOK2 := hOK
  obtain ⟨hcc, -, -, -, -, -, -, -, -⟩ := hOK2
  obtain ⟨sN, hsNP, hsN⟩ := _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.exists_common_denominator_of_secondGenerators C _ _ hNn
  obtain ⟨sJ, hsJP, hsJ₁, -⟩ := _root_.Desingularization.FunctorialResolution.LaurentCharts.GeneratorTransfer.exists_common_denominator_transition C _ _ hJJ
  obtain ⟨hA, -, hGnh, -, hcn0, hπ, hGn2, -, hL, hzero⟩ := hD
  obtain ⟨hA', -, hGnh', -, hcn0', hπ', hGn2', -, hL', hzero'⟩ := hD'
  obtain ⟨hAO, G₁, a₁, hG₁0, -, ha₁, hy₁, hs₁⟩ := _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.exists_chart_cover_of_admissible R W G C hcc O l hA
  obtain ⟨hAO', G₂, a₂, hG₂0, -, ha₂, hy₂, hs₂⟩ := _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.exists_chart_cover_of_admissible R W G C hcc O' l' hA'
  have hB₁ : ∀ a : Γ(W.variety.X, ⊤), (single 0 (algebraMap _ (FractionRing Γ(W.variety.X, ⊤)) a) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra _ G.rank) ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l :=
    fun a => _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.adjoinLaurentChart_le_normalizedLaurentChart O l (Algebra.subset_adjoin (Or.inl (Or.inl (Or.inl ⟨_, hAO a, rfl⟩))))
  have hB₂ : ∀ a : Γ(W.variety.X, ⊤), (single 0 (algebraMap _ (FractionRing Γ(W.variety.X, ⊤)) a) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra _ G.rank) ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O' l' :=
    fun a => _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.adjoinLaurentChart_le_normalizedLaurentChart O' l' (Algebra.subset_adjoin (Or.inl (Or.inl (Or.inl ⟨_, hAO' a, rfl⟩))))
  obtain ⟨e₂, he₂0, he₂I, he₂T, he₂iT, hφO₂, hrat₂⟩ :=
    _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartSandwich.chart_sandwich_perfect_field p R W G Y hY b₁ b₂ φ₁ φ₂ hφ₁ hφ₂ O O' l l' hA hA'
  obtain ⟨e₁, he₁0, he₁I, he₁T, he₁iT, hφO₁, hrat₁⟩ :=
    _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartSandwich.chart_sandwich_perfect_field p R W G Y hY b₂ b₁ φ₂ φ₁ hφ₂ hφ₁ O' O l' l hA' hA
  have hl0 : ∀ D, l D ≠ 0 := by
    have hA2 := hA
    obtain ⟨-, hl, -⟩ := hA2
    exact hl
  have hl0' : ∀ D, l' D ≠ 0 := by
    have hA2 := hA'
    obtain ⟨-, hl, -⟩ := hA2
    exact hl
  have hφl : ∀ D, φ₁ (l D) ≠ 0 := fun D => (map_ne_zero φ₁).2 (hl0 D)
  have hφl' : ∀ D, φ₂ (l' D) ≠ 0 := fun D => (map_ne_zero φ₂).2 (hl0' D)
  have hsN0 : sN ≠ 0 := fun h0 => hsNP (h0 ▸ P.zero_mem)
  have hsJ0 : sJ ≠ 0 := fun h0 => hsJP (h0 ▸ P.zero_mem)
  have hbc₂ : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ₂ (Set.range (algebraMap Γ(Y.variety.X, ⊤) (FractionRing Γ(Y.variety.X, ⊤))) ∪ {(algebraMap Γ(Y.variety.X, ⊤) (FractionRing Γ(Y.variety.X, ⊤)) 1)⁻¹}) (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O' l') = _root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart (Algebra.adjoin k (φ₂ '' (O' : Set (FractionRing Γ(W.variety.X, ⊤))) ∪
      (Set.range (algebraMap Γ(Y.variety.X, ⊤) (FractionRing Γ(Y.variety.X, ⊤))) ∪ {(algebraMap Γ(Y.variety.X, ⊤) (FractionRing Γ(Y.variety.X, ⊤)) 1)⁻¹}))) (fun D => φ₂ (l' D)) := by
    have hIcl := _root_.Desingularization.FunctorialResolution.LaurentCharts.FlatBaseChange.baseChange_integralClosure_laurentChart k s W Y b₂ φ₂ hφ₂ 1 one_ne_zero G.rank (_root_.Desingularization.FunctorialResolution.LaurentCharts.adjoinLaurentChart O' l')
      (fun x => Algebra.subset_adjoin (Or.inl (Or.inl (Or.inl ⟨_, hAO' x, rfl⟩))))
    exact _root_.Desingularization.FunctorialResolution.LaurentIntegralClosure.baseChangeChart_normalizedLaurentChart φ₂ _ (fun c => Or.inl ⟨_, (hφ₂ _).symm⟩) O' l' hIcl
  have hbc₁ : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ₁ (Set.range (algebraMap Γ(Y.variety.X, ⊤) (FractionRing Γ(Y.variety.X, ⊤))) ∪ {(algebraMap Γ(Y.variety.X, ⊤) (FractionRing Γ(Y.variety.X, ⊤)) 1)⁻¹}) (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l) = _root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart (Algebra.adjoin k (φ₁ '' (O : Set (FractionRing Γ(W.variety.X, ⊤))) ∪
      (Set.range (algebraMap Γ(Y.variety.X, ⊤) (FractionRing Γ(Y.variety.X, ⊤))) ∪ {(algebraMap Γ(Y.variety.X, ⊤) (FractionRing Γ(Y.variety.X, ⊤)) 1)⁻¹}))) (fun D => φ₁ (l D)) := by
    have hIcl := _root_.Desingularization.FunctorialResolution.LaurentCharts.FlatBaseChange.baseChange_integralClosure_laurentChart k s W Y b₁ φ₁ hφ₁ 1 one_ne_zero G.rank (_root_.Desingularization.FunctorialResolution.LaurentCharts.adjoinLaurentChart O l)
      (fun x => Algebra.subset_adjoin (Or.inl (Or.inl (Or.inl ⟨_, hAO x, rfl⟩))))
    exact _root_.Desingularization.FunctorialResolution.LaurentIntegralClosure.baseChangeChart_normalizedLaurentChart φ₁ _ (fun c => Or.inl ⟨_, (hφ₁ _).symm⟩) O l hIcl
  have hR2c : _root_.Desingularization.FunctorialResolution.LaurentCharts.GradedCharts.IsIntegrallyClosedIn (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ₂ (Set.range (algebraMap Γ(Y.variety.X, ⊤) (FractionRing Γ(Y.variety.X, ⊤))) ∪ {(algebraMap Γ(Y.variety.X, ⊤) (FractionRing Γ(Y.variety.X, ⊤)) 1)⁻¹}) (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedGradedBlowup (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O' l') Gn' cn' nn')) := by
    have hI := _root_.Desingularization.FunctorialResolution.LaurentCharts.FlatBaseChange.baseChange_integralClosure_laurentChart k s W Y b₂ φ₂ hφ₂ 1 one_ne_zero G.rank
      (Algebra.adjoin k ((_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O' l' : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing Γ(W.variety.X, ⊤)) G.rank)) ∪
        (fun g => g * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse cn' nn') '' Gn')) (fun x => Algebra.subset_adjoin (Or.inl (hB₂ x)))
    have e : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ₂ (Set.range (algebraMap Γ(Y.variety.X, ⊤) (FractionRing Γ(Y.variety.X, ⊤))) ∪ {(algebraMap Γ(Y.variety.X, ⊤) (FractionRing Γ(Y.variety.X, ⊤)) 1)⁻¹}) (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedGradedBlowup (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O' l') Gn' cn' nn') = _ := hI
    rw [e]; exact _root_.Desingularization.FunctorialResolution.LaurentCharts.GradedCharts.integrallyClosedIn_integralClosure _
  have hR1c : _root_.Desingularization.FunctorialResolution.LaurentCharts.GradedCharts.IsIntegrallyClosedIn (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ₁ (Set.range (algebraMap Γ(Y.variety.X, ⊤) (FractionRing Γ(Y.variety.X, ⊤))) ∪ {(algebraMap Γ(Y.variety.X, ⊤) (FractionRing Γ(Y.variety.X, ⊤)) 1)⁻¹}) (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedGradedBlowup (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l) Gn cn nn)) := by
    have hI := _root_.Desingularization.FunctorialResolution.LaurentCharts.FlatBaseChange.baseChange_integralClosure_laurentChart k s W Y b₁ φ₁ hφ₁ 1 one_ne_zero G.rank
      (Algebra.adjoin k ((_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing Γ(W.variety.X, ⊤)) G.rank)) ∪
        (fun g => g * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse cn nn) '' Gn)) (fun x => Algebra.subset_adjoin (Or.inl (hB₁ x)))
    have e : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ₁ (Set.range (algebraMap Γ(Y.variety.X, ⊤) (FractionRing Γ(Y.variety.X, ⊤))) ∪ {(algebraMap Γ(Y.variety.X, ⊤) (FractionRing Γ(Y.variety.X, ⊤)) 1)⁻¹}) (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedGradedBlowup (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l) Gn cn nn) = _ := hI
    rw [e]; exact _root_.Desingularization.FunctorialResolution.LaurentCharts.GradedCharts.integrallyClosedIn_integralClosure _
  have hh0 : h ≠ 0 := by
    intro h0; apply hhQ
    have : (⟨_, hhT⟩ : (Algebra.adjoin Γ(Y.variety.X, ⊤) ((φ₁ '' (C3 : Set (FractionRing Γ(W.variety.X, ⊤)))) ∪ φ₂ '' (C3' : Set (FractionRing Γ(W.variety.X, ⊤)))))) = 0 := Subtype.ext (by simp [h0])
    rw [this]; exact Q.zero_mem
  have hh0' : h' ≠ 0 := by
    intro h0; apply hhQ
    have : (⟨_, hhT⟩ : (Algebra.adjoin Γ(Y.variety.X, ⊤) ((φ₁ '' (C3 : Set (FractionRing Γ(W.variety.X, ⊤)))) ∪ φ₂ '' (C3' : Set (FractionRing Γ(W.variety.X, ⊤)))))) = 0 := Subtype.ext (by simp [h0])
    rw [this]; exact Q.zero_mem
  have hzN : ∀ c : FractionRing Γ(W.variety.X, ⊤), c ∈ C3 → (single 0 c : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing Γ(W.variety.X, ⊤)) G.rank) ∈
      _root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedGradedBlowup (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l) Gn cn nn := fun c hc => by
    have : (single 0 c : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing Γ(W.variety.X, ⊤)) G.rank) ∈ (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.degreeZeroPart (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedGradedBlowup (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l) Gn cn nn) : Set _) := by
      rw [← hzero]; exact ⟨c, hc, rfl⟩
    exact this.1
  have hzN' : ∀ c : FractionRing Γ(W.variety.X, ⊤), c ∈ C3' → (single 0 c : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing Γ(W.variety.X, ⊤)) G.rank) ∈
      _root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedGradedBlowup (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O' l') Gn' cn' nn' := fun c hc => by
    have : (single 0 c : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing Γ(W.variety.X, ⊤)) G.rank) ∈ (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.degreeZeroPart (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedGradedBlowup (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O' l') Gn' cn' nn') : Set _) := by
      rw [← hzero']; exact ⟨c, hc, rfl⟩
    exact this.1
  have hOC : ∀ o ∈ O, o ∈ C3 := fun o ho => by
    have h1 : (single 0 o : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing Γ(W.variety.X, ⊤)) G.rank) ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedGradedBlowup (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l) Gn cn nn :=
      _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.le_normalizedGradedBlowup _ _ _ _ (_root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.adjoinLaurentChart_le_normalizedLaurentChart O l (Algebra.subset_adjoin (Or.inl (Or.inl (Or.inl ⟨o, ho, rfl⟩)))))
    have h2 : (single 0 o : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing Γ(W.variety.X, ⊤)) G.rank) ∈ (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.degreeZeroPart (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedGradedBlowup (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l) Gn cn nn) : Set _) :=
      ⟨h1, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalizedBlowupQuotient.single_zero_mem_constants (k := k) _⟩
    rw [← hzero] at h2
    obtain ⟨c, hc, hco⟩ := h2
    have : c = o := by simpa using congrArg (fun f : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing Γ(W.variety.X, ⊤)) G.rank => f.coeff 0) hco
    rw [← this]; exact hc
  have hOC' : ∀ o ∈ O', o ∈ C3' := fun o ho => by
    have h1 : (single 0 o : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing Γ(W.variety.X, ⊤)) G.rank) ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedGradedBlowup (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O' l') Gn' cn' nn' :=
      _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.le_normalizedGradedBlowup _ _ _ _ (_root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.adjoinLaurentChart_le_normalizedLaurentChart O' l' (Algebra.subset_adjoin (Or.inl (Or.inl (Or.inl ⟨o, ho, rfl⟩)))))
    have h2 : (single 0 o : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing Γ(W.variety.X, ⊤)) G.rank) ∈ (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.degreeZeroPart (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedGradedBlowup (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O' l') Gn' cn' nn') : Set _) :=
      ⟨h1, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalizedBlowupQuotient.single_zero_mem_constants (k := k) _⟩
    rw [← hzero'] at h2
    obtain ⟨c, hc, hco⟩ := h2
    have : c = o := by simpa using congrArg (fun f : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing Γ(W.variety.X, ⊤)) G.rank => f.coeff 0) hco
    rw [← this]; exact hc
  have hgs : (single 0 g : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing Γ(W.variety.X, ⊤)) G.rank) ∈
      Submodule.span (_root_.Desingularization.FunctorialResolution.LaurentCharts.adjoinInverseConstant (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedGradedBlowup (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l) Gn cn nn) h)
        (Set.image2 (· * ·) (_root_.Desingularization.FunctorialResolution.LaurentCharts.thirdGeneratorSet C (_root_.Desingularization.FunctorialResolution.LaurentCharts.adjoinInverseConstant (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedGradedBlowup (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l) Gn cn nn) h))
          (_root_.Desingularization.FunctorialResolution.LaurentCharts.thirdGeneratorSet C (_root_.Desingularization.FunctorialResolution.LaurentCharts.adjoinInverseConstant (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedGradedBlowup (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l) Gn cn nn) h))) := by
    have : g ∈ (Submodule.span (Algebra.adjoin Γ(W.variety.X, ⊤) ((C3 : Set (FractionRing Γ(W.variety.X, ⊤))) ∪ {h⁻¹}))
      {g | g ∈ L} : Set (FractionRing Γ(W.variety.X, ⊤))) := Submodule.subset_span hg
    rw [hsp] at this
    exact this
  obtain ⟨M₁, M₂, M₃, hx₂R, hx₁R, hε, hε', hdesc⟩ := _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.thirdChart_common_scaling (_root_.Desingularization.FunctorialResolution.FiberPointConstruction.goodSetupSubmodule G) (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.singularLocusIdeal R W) C hOK hH b₁.morphism.appTop.hom
    b₂.morphism.appTop.hom hb₁ hb₂ φ₁ φ₂ hφ₁ hφ₂ sN hsN0 hsN sJ hsJ0 hsJ₁ O O' l l' Gn Gn' cn cn' nn nn' hAO hAO' hφl hφl'
    hGnh hGnh' hcn0 hcn0' hπ hπ' hGn2 hGn2' _ _ hL hL' G₁ a₁ hG₁0 ha₁ hy₁ hs₁ G₂ a₂ hG₂0 ha₂ hy₂ hs₂ (Set.range (algebraMap Γ(Y.variety.X, ⊤) (FractionRing Γ(Y.variety.X, ⊤))) ∪ {(algebraMap Γ(Y.variety.X, ⊤) (FractionRing Γ(Y.variety.X, ⊤)) 1)⁻¹})
    (fun b => Or.inl ⟨b, rfl⟩) _ _ (Algebra.adjoin_mono (Set.union_subset_union_right _ Set.subset_union_left))
    (Algebra.adjoin_mono (Set.union_subset_union_right _ Set.subset_union_left)) e₂ e₁ he₂0 he₁0 he₂I he₁I hφO₂ hφO₁
    (fun D => ⟨(hrat₂ D).2.2.1, (hrat₂ D).2.2.2⟩) (fun D => ⟨(hrat₁ D).2.2.1, (hrat₁ D).2.2.2⟩) hbc₂ hbc₁ hR2c hR1c
    h h' hh0 hh0' (hzN h hh3) (hzN' h' hh3') g hgs
  have hGnHom : ∀ g ∈ Gn, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneous g := fun g hg => by
    obtain ⟨n, c, -, rfl⟩ := hGnh g hg
    exact ⟨n, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.homogeneous_single n c⟩
  have hGnHom' : ∀ g ∈ Gn', _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneous g := fun g hg => by
    obtain ⟨n, c, -, rfl⟩ := hGnh' g hg
    exact ⟨n, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.homogeneous_single n c⟩
  have hs2 : ∀ x, x ≠ 0 → algebraMap Γ(Y.variety.X, ⊤) (FractionRing Γ(Y.variety.X, ⊤)) x ≠ 0 :=
    fun x hx h0 => hx (IsFractionRing.injective Γ(Y.variety.X, ⊤) (FractionRing Γ(Y.variety.X, ⊤)) (h0.trans (map_zero _).symm))
  have hε2 := _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.exists_pow_mul_mem_adjoin_of_piInverted φ₂ (Set.range (algebraMap Γ(Y.variety.X, ⊤) (FractionRing Γ(Y.variety.X, ⊤))) ∪ {(algebraMap Γ(Y.variety.X, ⊤) (FractionRing Γ(Y.variety.X, ⊤)) 1)⁻¹}) _ (_root_.Desingularization.FunctorialResolution.LaurentCharts.GradedCharts.normalizedGradedBlowup_isGradedSubalgebra _ (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart_isGraded O' l') Gn' hGnHom' cn' nn') _ hzero'
    (mul_ne_zero he₂0 (hs2 sN hsN0)) hx₂R hε
  have hε1 := _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.exists_pow_mul_mem_adjoin_of_piInverted φ₁ (Set.range (algebraMap Γ(Y.variety.X, ⊤) (FractionRing Γ(Y.variety.X, ⊤))) ∪ {(algebraMap Γ(Y.variety.X, ⊤) (FractionRing Γ(Y.variety.X, ⊤)) 1)⁻¹}) _ (_root_.Desingularization.FunctorialResolution.LaurentCharts.GradedCharts.normalizedGradedBlowup_isGradedSubalgebra _ (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart_isGraded O l) Gn hGnHom cn nn) _ hzero
    (mul_ne_zero he₁0 (hs2 sN hsN0)) hx₁R hε'
  refine _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.thirdChart_localized_agreement φ₁ φ₂ b₂.morphism.appTop.hom hφ₂ C3 C3' L' P Q hQP h h' hh3 hh3' hhT hhQ sN sJ hsNP hsJP O O' hOC hOC'
    (fun c => ⟨_, rfl⟩) l l' hφl hφl' cn cn' ((map_ne_zero φ₁).2 hcn0) ((map_ne_zero φ₂).2 hcn0') nn nn'
    e₂ e₁ he₂0 he₁0 he₂T he₂iT he₁T he₁iT (fun D => ⟨(hrat₂ D).1, (hrat₂ D).2.1⟩) (Set.range (algebraMap Γ(Y.variety.X, ⊤) (FractionRing Γ(Y.variety.X, ⊤))) ∪ {(algebraMap Γ(Y.variety.X, ⊤) (FractionRing Γ(Y.variety.X, ⊤)) 1)⁻¹}) ?_ hε2 hε1 _ _ ?_ g
    M₁ M₂ M₃ hdesc
  · rintro z (⟨b, rfl⟩ | hz)
    · exact Subalgebra.algebraMap_mem _ b
    · rw [Set.mem_singleton_iff.1 hz, map_one, inv_one]; exact Subalgebra.one_mem _
  · intro z hz
    rw [hsp']
    exact _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.span_subset_span_of_forall_mem (B := k) (fun x hx => Algebra.subset_adjoin (Or.inl hx)) hz

end

end

end Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.ThirdChartPieces
