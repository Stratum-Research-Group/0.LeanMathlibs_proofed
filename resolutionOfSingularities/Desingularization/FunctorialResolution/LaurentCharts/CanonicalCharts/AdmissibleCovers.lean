import Desingularization.FunctorialResolution.FiberPointConstruction.CanonicalChains
import Desingularization.FunctorialResolution.FiberPointConstruction.ChainData
import Desingularization.FunctorialResolution.GoodSetups.Definitions
import Desingularization.FunctorialResolution.GradedLaurentCharts.ChainData
import Desingularization.FunctorialResolution.GradedLaurentCharts.ChartChains
import Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebraGradings
import Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.HomogeneousChartCovers
import Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.MonomialFieldMaps
import Desingularization.FunctorialResolution.LaurentCharts.ChainSettings
import Desingularization.FunctorialResolution.LaurentCharts.Definitions
import Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.MonomialFractionField
import Desingularization.FunctorialResolution.NormalizedReesAlgebra.Definitions
import Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule.PrincipalizationInputs
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
namespace Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.AdmissibleCovers
universe u

section

open AlgebraicGeometry AddMonoidAlgebra

attribute [local instance] _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.algebraFunctionField

variable {k : Type u} [Field k] {s j : ℕ}

set_option maxHeartbeats 800000 in
theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.exists_chart_cover_of_admissible (R : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule k s j) (W : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s) {w : W.variety.X} (G : _root_.Desingularization.FunctorialResolution.GoodSetups.GoodSetup R W w) [IsDomain Γ(W.variety.X, ⊤)]
    (C : _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ChainData Γ(W.variety.X, ⊤) (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField Γ(W.variety.X, ⊤) G.rank))
    (hcc : Submodule.span Γ(W.variety.X, ⊤) (Set.range C.chartGenerator) = _root_.Desingularization.FunctorialResolution.FiberPointConstruction.goodSetupSubmodule G * (_root_.Desingularization.FunctorialResolution.FiberPointConstruction.goodSetupSubmodule G * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.singularLocusIdeal R W)))
    (O : Subalgebra k (FractionRing Γ(W.variety.X, ⊤))) (l : Fin G.rank → FractionRing Γ(W.variety.X, ⊤)) (hO : _root_.Desingularization.FunctorialResolution.LaurentCharts.IsAdmissibleChart R W G O l) :
    (∀ a : Γ(W.variety.X, ⊤), algebraMap _ (FractionRing Γ(W.variety.X, ⊤)) a ∈ O) ∧
    ∃ (Gc : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing Γ(W.variety.X, ⊤)) G.rank) (a : Fin C.chartCount → _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing Γ(W.variety.X, ⊤)) G.rank),
      _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField Γ(W.variety.X, ⊤) G.rank Gc ≠ 0 ∧ (∃ m : Fin G.rank → ℤ, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneousOfDegree Gc m) ∧
      (∀ i, a i ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l) ∧
      (∀ i, ∃ y ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l, _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField Γ(W.variety.X, ⊤) G.rank y = C.chartGenerator i * (_root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField Γ(W.variety.X, ⊤) G.rank Gc)⁻¹) ∧
      ∑ i, _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField Γ(W.variety.X, ⊤) G.rank (a i) * (C.chartGenerator i * (_root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField Γ(W.variety.X, ⊤) G.rank Gc)⁻¹) = 1 := by
  obtain ⟨h1, h2⟩ := hO
  obtain ⟨c, s', α, δ, Of, φ, h1⟩ := h1
  have hinj := IsFractionRing.injective Γ(W.variety.X, ⊤) (FractionRing Γ(W.variety.X, ⊤))
  have hc0 : algebraMap Γ(W.variety.X, ⊤) (FractionRing Γ(W.variety.X, ⊤)) c ≠ 0 :=
    fun h => h1.1 (hinj (h.trans (map_zero _).symm))
  have hs0 : algebraMap Γ(W.variety.X, ⊤) (FractionRing Γ(W.variety.X, ⊤)) s' ≠ 0 :=
    fun h => h1.2.1 (hinj (h.trans (map_zero _).symm))
  have hrat := h1.2.2.2.2.2.2.2.2.1
  have hOeq := h1.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hOfO : ∀ x ∈ Of, x ∈ O := fun x hx => by
    rw [hOeq]; exact Algebra.subset_adjoin (Or.inl hx)
  have hA : ∀ a : Γ(W.variety.X, ⊤), algebraMap _ (FractionRing Γ(W.variety.X, ⊤)) a ∈ O := fun a => by
    refine hOfO _ (hrat (Or.inl (Or.inl (Or.inl (Or.inr ⟨a * c, Ideal.mul_mem_left _ _ h1.2.2.2.2.1, ?_⟩)))))
    rw [map_mul, mul_div_assoc, div_self hc0, mul_one]
  have hS : ∀ x ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.singularLocusIdeal R W, algebraMap _ (FractionRing Γ(W.variety.X, ⊤)) x *
      (algebraMap _ (FractionRing Γ(W.variety.X, ⊤)) s')⁻¹ ∈ O := fun x hx => by
    refine hOfO _ (hrat (Or.inl (Or.inl (Or.inr ⟨x, hx, ?_⟩))))
    rw [div_eq_mul_inv]
  refine ⟨hA, ?_⟩
  have hl0 := h2.1
  have hf := h2.2.2.2.2.1
  have ht := h2.2.2.2.2.2
  obtain ⟨f, hf⟩ := hf
  obtain ⟨t, ht⟩ := ht
  exact _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.exists_homogeneous_chart_cover G.baseIdeal G.chartIdeal (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.singularLocusIdeal R W) G.componentIdeal G.degree C.chartGenerator hcc O l t (algebraMap _ _ f) (algebraMap _ _ s') hA hl0
    (fun D => (ht.2.2.2 D).1) ht.2.1 ht.1 ht.2.2.1 (fun D => (ht.2.2.2 D).2) hf.2.1 ⟨f, hf.1, rfl⟩ hf.2.2
    hs0 ⟨s', h1.2.2.2.2.2.1, rfl⟩ hS

end

end Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.AdmissibleCovers
