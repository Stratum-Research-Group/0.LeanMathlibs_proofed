import Desingularization.FunctorialResolution.ChartChainConditions
import Desingularization.FunctorialResolution.FiberPointConstruction.ChainData
import Desingularization.FunctorialResolution.GoodSetups.Definitions
import Desingularization.FunctorialResolution.GradedLaurentCharts.ChartChains
import Desingularization.FunctorialResolution.GroupoidQuotient.QuotientConditions
import Desingularization.FunctorialResolution.GroupoidSmoothness.JetPresentation.BigradedDataAndJets
import Desingularization.FunctorialResolution.GroupoidSmoothness.JetPresentation.JetBasisChangeIdeal
import Desingularization.FunctorialResolution.JetCoversAndArcLifts
import Desingularization.FunctorialResolution.JetTubes.JetSetup.Defs
import Desingularization.FunctorialResolution.JetTubes.JetSetup.FormalPoints
import Desingularization.FunctorialResolution.JetTubes.JetSetup.TubeChart.TubeCovers
import Desingularization.FunctorialResolution.NormalizedChartConditions
import Desingularization.FunctorialResolution.NormalizedReesAlgebra.Definitions
import Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule.PrincipalizationInputs
import Desingularization.FunctorialResolution.VectorExtensionGroup.VectorExtensionGroup
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
import Desingularization.NormalizedBlowupModels.ToricLogRegularity
namespace Desingularization.FunctorialResolution.FiberPointConstruction.CanonicalChains
universe u

section

open AlgebraicGeometry CategoryTheory

noncomputable section

attribute [local instance] _root_.Desingularization.FunctorialResolution.GoodSetups.globalSectionsAlgebra

variable {k : Type u} [Field k] {s j : ℕ}

def _root_.Desingularization.FunctorialResolution.FiberPointConstruction.goodSetupSubmodule {R : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule k s j} {W : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s} {w : W.variety.X} (G : _root_.Desingularization.FunctorialResolution.GoodSetups.GoodSetup R W w) :
    Submodule Γ(W.variety.X, ⊤) (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField Γ(W.variety.X, ⊤) G.rank) :=
  _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.weightedMonomialSubmodule (G.chartIdeal ^ 1 * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.singularLocusIdeal R W ^ 1) G.baseIdeal G.componentIdeal G.degree

def _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ChainIsCanonical (R : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule k s j) (W : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s) (w : W.variety.X) {r : ℕ}
    (C : _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ChainData Γ(W.variety.X, ⊤) (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField Γ(W.variety.X, ⊤) r)) : Prop :=
  ∀ (Y : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s) (hY : IsAffine Y.variety.X) (y : Y.variety.X), R.IsGenericUnresolvedPoint Y y → ∀ b₁ b₂ : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInputHom Y W, b₁.morphism y = w → b₂.morphism y = w →
    ∀ (φ₁ φ₂ : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField Γ(W.variety.X, ⊤) r →+* _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField Γ(Y.variety.X, ⊤) r),
      φ₁.comp (algebraMap (MvPolynomial (Fin r) Γ(W.variety.X, ⊤)) _) =
        (algebraMap (MvPolynomial (Fin r) Γ(Y.variety.X, ⊤)) _).comp (MvPolynomial.map b₁.morphism.appTop.hom) →
      φ₂.comp (algebraMap (MvPolynomial (Fin r) Γ(W.variety.X, ⊤)) _) =
        (algebraMap (MvPolynomial (Fin r) Γ(Y.variety.X, ⊤)) _).comp (MvPolynomial.map b₂.morphism.appTop.hom) →
      _root_.Desingularization.FunctorialResolution.FiberPointConstruction.CenterGeneratorsAgreeNear C (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.primeAtPoint Y hY y).asIdeal φ₁ φ₂ ∧ _root_.Desingularization.FunctorialResolution.FiberPointConstruction.JetGeneratorsAgreeNear C (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.primeAtPoint Y hY y).asIdeal φ₁ φ₂

def _root_.Desingularization.FunctorialResolution.FiberPointConstruction.SmoothBaseNeighborhoodExists : Prop :=
  ∀ (k : Type u) [Field k] [PerfectField k] (p : ℕ) [Fact p.Prime] [CharP k p] (s j : ℕ) (R : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule k s j)
    (W : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s) (w : W.variety.X) (hW : IsAffine W.variety.X), R.IsGenericUnresolvedPoint W w → _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.singularLocusIdeal R W = (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.primeAtPoint W hW w).asIdeal →
    ∀ (Y : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s) (hY : IsAffine Y.variety.X) (y : Y.variety.X), R.IsGenericUnresolvedPoint Y y → ∀ b₁ b₂ : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInputHom Y W, b₁.morphism y = w → b₂.morphism y = w →
    Algebra.FiniteType k Γ(Y.variety.X, ⊤) ∧ IsReduced Γ(Y.variety.X, ⊤) ∧
    (∃ a₁ a₂ : Γ(W.variety.X, ⊤) →ₐ[k] Γ(Y.variety.X, ⊤), (a₁ : Γ(W.variety.X, ⊤) →+* Γ(Y.variety.X, ⊤)) = b₁.morphism.appTop.hom ∧
      (a₂ : Γ(W.variety.X, ⊤) →+* Γ(Y.variety.X, ⊤)) = b₂.morphism.appTop.hom) ∧
    ∃ (s : Γ(Y.variety.X, ⊤)) (l : ℕ), s ∉ (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.primeAtPoint Y hY y).asIdeal ∧
      (l = 0 ∨ Infinite (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.primeAtPoint Y hY y).asIdeal.ResidueField) ∧
      ∀ b ∈ ({b₁, b₂} : Set (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInputHom Y W)),
        letI : Algebra Γ(W.variety.X, ⊤) (Localization.Away s) :=
          ((algebraMap Γ(Y.variety.X, ⊤) (Localization.Away s)).comp b.morphism.appTop.hom).toAlgebra
        Algebra.Smooth Γ(W.variety.X, ⊤) (Localization.Away s) ∧
          Module.Free (Localization.Away s) (KaehlerDifferential Γ(W.variety.X, ⊤) (Localization.Away s)) ∧
          Module.finrank (Localization.Away s) (KaehlerDifferential Γ(W.variety.X, ⊤) (Localization.Away s)) = l

def _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ChainCanonicalOfBounds : Prop :=
  ∀ (k : Type u) [Field k] [PerfectField k] [_root_.Desingularization.PerfectBaseField k] (p : ℕ) [Fact p.Prime] [CharP k p] (s j : ℕ)
    (R : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule k s j) (W : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s) (w : W.variety.X) (G : _root_.Desingularization.FunctorialResolution.GoodSetups.GoodSetup R W w) (q m : ℕ)
    [IsDomain (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.powerSubalgebra k G.reesData.baseIdeal q)] (S : _root_.Desingularization.FunctorialResolution.JetTubes.JetSetup k Γ(W.variety.X, ⊤) (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField Γ(W.variety.X, ⊤) G.rank) G.reesData q m) (T6 : S.TubeCover)
    (hρ : _root_.Desingularization.FunctorialResolution.GroupoidQuotient.IsRepresentation S.ρ) (F : _root_.Desingularization.LogRegularModels.TorusInvariantPair k S.AmbientFunctionField (S.jetData.rank + 2)) (ι Λ : Type) [Fintype ι] [Fintype Λ]
    (Ach : ι → Subalgebra k S.AmbientFunctionField) (ci cj : Λ → ι) (hh : Λ → _root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField S.jetData.rank (S.L + S.jetData.rank) S.AmbientFunctionField)
    (J : _root_.Desingularization.LogRegularModels.IdealSheaf k S.AmbientFunctionField) (k₀ d : ℕ) (C : _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ChainData Γ(W.variety.X, ⊤) (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField Γ(W.variety.X, ⊤) G.rank)),
    S.groupoidIdeal ≤ S.jetData.basisChangeIdeal k →
    _root_.Desingularization.FunctorialResolution.NormInvariantUnderGroupoid S Ach J → _root_.Desingularization.FunctorialResolution.JetCoverConditions S T6 hρ F Ach ci cj hh J k₀ d → _root_.Desingularization.FunctorialResolution.FiberPointConstruction.IsRegularChain G.baseIdeal (_root_.Desingularization.FunctorialResolution.FiberPointConstruction.goodSetupSubmodule G) (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.singularLocusIdeal R W) C →
    _root_.Desingularization.FunctorialResolution.FiberPointConstruction.JetGeneratorsCutOutBound S Ach J d C → _root_.Desingularization.FunctorialResolution.FiberPointConstruction.CenterGeneratorsMatchFitting k (_root_.Desingularization.FunctorialResolution.FiberPointConstruction.goodSetupSubmodule G) (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.singularLocusIdeal R W) G.reesData C.chartAlgebra (fun i => Set.range (C.centerGenerator i)) →
    _root_.Desingularization.FunctorialResolution.GeneratorNormsMatchSections S Ach J d (fun i : (Σ i, Fin (C.centerCount i)) => C.secondChartAlgebra i.1 i.2) (fun i => Set.range (C.jetGenerator i.1 i.2)) →
    _root_.Desingularization.FunctorialResolution.GeneratorIdealsIntegrallyClosed (fun i : (Σ i, Fin (C.centerCount i)) => C.secondChartAlgebra i.1 i.2) (fun i => Set.range (C.jetGenerator i.1 i.2)) →
    _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ChainIsCanonical R W w C

end

end

end Desingularization.FunctorialResolution.FiberPointConstruction.CanonicalChains
