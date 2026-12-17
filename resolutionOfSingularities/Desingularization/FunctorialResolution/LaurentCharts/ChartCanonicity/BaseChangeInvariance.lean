import Desingularization.FunctorialResolution.FiberPointConstruction.CanonicalChains
import Desingularization.FunctorialResolution.FiberPointConstruction.ChainData
import Desingularization.FunctorialResolution.GoodSetups.Definitions
import Desingularization.FunctorialResolution.GradedLaurentCharts.ChainData
import Desingularization.FunctorialResolution.GradedLaurentCharts.ChartChains
import Desingularization.FunctorialResolution.LaurentCharts.BaseChangeOverlaps.BaseChangeOverlaps
import Desingularization.FunctorialResolution.LaurentCharts.BaseChangePairs.BaseChangePairs
import Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.MonomialFieldMaps
import Desingularization.FunctorialResolution.LaurentCharts.ChainSettings
import Desingularization.FunctorialResolution.LaurentCharts.ChartCanonicity.NormalizingGenerators
import Desingularization.FunctorialResolution.LaurentCharts.ChartCanonicity.TransitionGenerators
import Desingularization.FunctorialResolution.LaurentCharts.ChartConstruction.ChartConstruction
import Desingularization.FunctorialResolution.LaurentCharts.GeneratorTransfer.CommonDenominators
import Desingularization.FunctorialResolution.NormalizedReesAlgebra.Definitions
import Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule.PrincipalizationInputs
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
namespace Desingularization.FunctorialResolution.LaurentCharts.ChartCanonicity.BaseChangeInvariance
universe u

section

open AlgebraicGeometry CategoryTheory

attribute [local instance] _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.algebraFunctionField

def _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartCanonicity.ChartBaseChangeInvariance : Prop :=
  ∀ (k : Type u) [Field k] [PerfectField k] (p : ℕ) [Fact p.Prime] [CharP k p] (s j : ℕ) (R : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule k s j)
    (W : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s) (w : W.variety.X) (G : _root_.Desingularization.FunctorialResolution.GoodSetups.GoodSetup R W w),
    letI := G.isDomain
    ∀ C : _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ChainData Γ(W.variety.X, ⊤) (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField Γ(W.variety.X, ⊤) G.rank), _root_.Desingularization.FunctorialResolution.LaurentCharts.HasChainSetting R W G C →
      ∀ (Cn Cn' : Subalgebra Γ(W.variety.X, ⊤) (FractionRing Γ(W.variety.X, ⊤))) (d d' : _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartConstruction.ChartDatum (FractionRing Γ(W.variety.X, ⊤)) k G.rank),
        _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartConstruction.IsConstructedChart R W G C Cn d → _root_.Desingularization.FunctorialResolution.LaurentCharts.IsPinnedChartDatum R W G C d → _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartConstruction.IsConstructedChart R W G C Cn' d' → _root_.Desingularization.FunctorialResolution.LaurentCharts.IsPinnedChartDatum R W G C d' →
        ∀ (Y : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s) (hY : IsAffine Y.variety.X) (_hYd : IsDomain Γ(Y.variety.X, ⊤)) (y : Y.variety.X), R.IsGenericUnresolvedPoint Y y →
          ∀ b₁ b₂ : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInputHom Y W, b₁.morphism y = w → b₂.morphism y = w →
          ∀ (φ₁ φ₂ : FractionRing Γ(W.variety.X, ⊤) →+* FractionRing Γ(Y.variety.X, ⊤)),
            (∀ x, φ₁ (algebraMap _ _ x) = algebraMap _ _ (b₁.morphism.appTop.hom x)) →
            (∀ x, φ₂ (algebraMap _ _ x) = algebraMap _ _ (b₂.morphism.appTop.hom x)) →
            ∃ a : Γ(Y.variety.X, ⊤), a ∉ (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.primeAtPoint Y hY y).asIdeal ∧ _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartConstruction.BaseChangePairCompatible W Y φ₁ φ₂ a d d'

variable {k : Type u} [Field k] {s j : ℕ}

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartCanonicity.chart_baseChange_invariance_of_context [PerfectField k] (p : ℕ) [Fact p.Prime] [CharP k p] (R : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule k s j) (W : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s)
    {w : W.variety.X} (G : _root_.Desingularization.FunctorialResolution.GoodSetups.GoodSetup R W w) [IsDomain Γ(W.variety.X, ⊤)] (C : _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ChainData Γ(W.variety.X, ⊤) (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField Γ(W.variety.X, ⊤) G.rank))
    (hCtx : _root_.Desingularization.FunctorialResolution.LaurentCharts.HasChainSetting R W G C) (Cn Cn' : Subalgebra Γ(W.variety.X, ⊤) (FractionRing Γ(W.variety.X, ⊤)))
    (d d' : _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartConstruction.ChartDatum (FractionRing Γ(W.variety.X, ⊤)) k G.rank) (hCd : _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartConstruction.IsConstructedChart R W G C Cn d) (hPd : _root_.Desingularization.FunctorialResolution.LaurentCharts.IsPinnedChartDatum R W G C d)
    (hCd' : _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartConstruction.IsConstructedChart R W G C Cn' d') (hPd' : _root_.Desingularization.FunctorialResolution.LaurentCharts.IsPinnedChartDatum R W G C d')
    (Y : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s) (hY : IsAffine Y.variety.X) [IsDomain Γ(Y.variety.X, ⊤)] (y : Y.variety.X) (hgen : R.IsGenericUnresolvedPoint Y y)
    (b₁ b₂ : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInputHom Y W) (hb₁ : b₁.morphism y = w) (hb₂ : b₂.morphism y = w)
    (φ₁ φ₂ : FractionRing Γ(W.variety.X, ⊤) →+* FractionRing Γ(Y.variety.X, ⊤))
    (h₁ : ∀ x, φ₁ (algebraMap _ _ x) = algebraMap _ _ (b₁.morphism.appTop.hom x))
    (h₂ : ∀ x, φ₂ (algebraMap _ _ x) = algebraMap _ _ (b₂.morphism.appTop.hom x)) :
    ∃ a : Γ(Y.variety.X, ⊤), a ∉ (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.primeAtPoint Y hY y).asIdeal ∧ _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartConstruction.BaseChangePairCompatible W Y φ₁ φ₂ a d d' := by
  haveI := G.isAffine
  haveI := hY
  obtain ⟨La, Ls, Lb, Le, N, e, hSet⟩ := hCtx
  have hOK : _root_.Desingularization.FunctorialResolution.FiberPointConstruction.IsCompatibleChain (_root_.Desingularization.FunctorialResolution.FiberPointConstruction.goodSetupSubmodule G) (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.singularLocusIdeal R W) C := hSet.1.1
  have hCan : _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ChainIsCanonical R W w C := hSet.2.2.1
  have hi₁ := _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.injective_of_fractionRing_map _ φ₁ h₁
  have hi₂ := _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.injective_of_fractionRing_map _ φ₂ h₂
  have hNJ := hCan Y hY y hgen b₁ b₂ hb₁ hb₂ (_root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.monomialFieldMap (r := G.rank) _ hi₁) (_root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.monomialFieldMap (r := G.rank) _ hi₂)
    (_root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.monomialFieldMap_comp _ hi₁) (_root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.monomialFieldMap_comp _ hi₂)
  obtain ⟨sN, hsNp, hsN₁, hsN₂⟩ := _root_.Desingularization.FunctorialResolution.LaurentCharts.GeneratorTransfer.exists_common_denominator_normalizing C _ _ hNJ.1
  obtain ⟨sJ, hsJp, hsJ₁, hsJ₂⟩ := _root_.Desingularization.FunctorialResolution.LaurentCharts.GeneratorTransfer.exists_common_denominator_transition C _ _ hNJ.2
  have hap : sN * sJ ∉ (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.primeAtPoint Y hY y).asIdeal := fun h =>
    ((Ideal.IsPrime.mem_or_mem inferInstance h).elim hsNp hsJp)
  have ha0 : sN * sJ ≠ 0 := fun h => hap (h ▸ Ideal.zero_mem _)
  have hsN0 : sN ≠ 0 := left_ne_zero_of_mul ha0
  have hsJ0 : sJ ≠ 0 := right_ne_zero_of_mul ha0
  obtain ⟨_, _, _, _, _, hA, -⟩ := hCd.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  obtain ⟨_, _, _, _, _, hA', -⟩ := hCd'.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hinj : ∀ {x : Γ(Y.variety.X, ⊤)}, x ≠ 0 → algebraMap Γ(Y.variety.X, ⊤) (FractionRing Γ(Y.variety.X, ⊤)) x ≠ 0 :=
    fun {x} hx h => hx (IsFractionRing.injective Γ(Y.variety.X, ⊤) (FractionRing Γ(Y.variety.X, ⊤)) (h.trans (map_zero _).symm))
  have hinv : ∀ (t u : Γ(Y.variety.X, ⊤)), u ≠ 0 → (φ : FractionRing Γ(W.variety.X, ⊤) →+* FractionRing Γ(Y.variety.X, ⊤)) →
      (O : Subalgebra k (FractionRing Γ(W.variety.X, ⊤))) →
      (algebraMap Γ(Y.variety.X, ⊤) (FractionRing Γ(Y.variety.X, ⊤)) t)⁻¹ ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.BaseChangeOverlaps.adjoinImageWithInverse φ (t * u) O := by
    intro t u hu φ O
    have e : (algebraMap Γ(Y.variety.X, ⊤) (FractionRing Γ(Y.variety.X, ⊤)) t)⁻¹ =
        (algebraMap Γ(Y.variety.X, ⊤) (FractionRing Γ(Y.variety.X, ⊤)) (t * u))⁻¹ *
          algebraMap Γ(Y.variety.X, ⊤) (FractionRing Γ(Y.variety.X, ⊤)) u := by
      rw [map_mul, mul_inv, mul_assoc, inv_mul_cancel₀ (hinj hu), mul_one]
    rw [e]
    exact Subalgebra.mul_mem _ (Algebra.subset_adjoin (Or.inr (Or.inr rfl)))
      (Algebra.subset_adjoin (Or.inr (Or.inl ⟨u, rfl⟩)))
  have hinvJ : (algebraMap Γ(Y.variety.X, ⊤) (FractionRing Γ(Y.variety.X, ⊤)) sJ)⁻¹ ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.BaseChangeOverlaps.adjoinImageWithInverse φ₁ (sN * sJ) d.baseAlgebra := by
    rw [mul_comm sN sJ]; exact hinv sJ sN hsN0 φ₁ d.baseAlgebra
  refine ⟨sN * sJ, hap, _root_.Desingularization.FunctorialResolution.LaurentCharts.BaseChangePairs.chart_pair_of_base_change p R W G C Cn Cn' d d' hCd hPd hCd' hPd' Y hY b₁ b₂ φ₁ φ₂ h₁ h₂ _ ha0
    ?_ ?_⟩
  · exact _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartCanonicity.normalizing_generators_clause R W G C hOK d d' hPd hPd' hA hA' Y b₁ b₂ hi₁ hi₂ φ₁ φ₂ h₁ h₂ _ sN ha0 hsN0
      ⟨hinv sN sJ hsJ0 φ₁ d.baseAlgebra, hinv sN sJ hsJ0 φ₂ d'.baseAlgebra⟩ hsN₁ hsN₂
  · exact _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartCanonicity.transition_generators_clause R W G C hOK d d' hPd hPd' hA hA' Y b₁ b₂ hi₁ hi₂ φ₁ φ₂ h₁ h₂ _ sJ ha0 hsJ0 hinvJ hsJ₁ hsJ₂

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartCanonicity.chart_baseChange_invariance : _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartCanonicity.ChartBaseChangeInvariance.{u} := by
  intro k _ _ p _ _ s j R W w G
  letI := G.isDomain
  intro C hCtx Cn Cn' d d' hCd hPd hCd' hPd' Y hY hYd y hgen b₁ b₂ hb₁ hb₂ φ₁ φ₂ h₁ h₂
  haveI := hYd
  exact _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartCanonicity.chart_baseChange_invariance_of_context p R W G C hCtx Cn Cn' d d' hCd hPd hCd' hPd' Y hY y hgen b₁ b₂ hb₁ hb₂ φ₁ φ₂ h₁ h₂

end

end Desingularization.FunctorialResolution.LaurentCharts.ChartCanonicity.BaseChangeInvariance
