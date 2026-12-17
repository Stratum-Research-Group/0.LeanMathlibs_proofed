import Desingularization.FunctorialResolution.FiberPointConstruction.ChainData
import Desingularization.FunctorialResolution.GradedLaurentCharts.IteratedInversionData
import Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebraGradings
import Desingularization.FunctorialResolution.LaurentCharts.ArcsToLaurentData
import Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupSequences.IntegralClosureOfSets
import Desingularization.FunctorialResolution.LaurentCharts.ChainSettings
import Desingularization.FunctorialResolution.LaurentCharts.Definitions
import Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.MonomialFractionField
import Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGluing.GluingChainCharts
import Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGluing.GluingHomogeneousElements
import Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGluing.GluingIntegralClosures
import Desingularization.FunctorialResolution.LaurentCharts.SpanProducts.ChartSpans
import Desingularization.FunctorialResolution.LaurentCharts.SpanProducts.ProductLinks
import Desingularization.FunctorialResolution.NormalizedReesAlgebra.Definitions
namespace Desingularization.FunctorialResolution.LaurentCharts.SpanProducts.LinkedProducts
universe u

section

open AddMonoidAlgebra

variable {A : Type u} [CommRing A] [IsDomain A] {r : ℕ} {k : Type u} [Field k] [Algebra k (FractionRing A)]

private theorem chartPart_eq_integralClosure (B : Subalgebra A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r)) (τ : Fin r → FractionRing A) :
    _root_.Desingularization.FunctorialResolution.LaurentCharts.laurentIntegralPart B τ = _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupSequences.integralClosureOfSet (Set.range (algebraMap A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r)) ∪ (((B : Set (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r)) ∪
      Set.range (fun D => _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.weightTwoMonomial D (τ D)))) ∪
      Set.range (fun D => _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r (single (-(2 • Pi.single D (1 : ℤ))) (τ D)⁻¹)))) :=
  _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupSequences.setOf_isIntegral_adjoin_eq _

private theorem integralClosure_union_integralClosure {L : Type u} [Field L] (S T : Set L) : _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupSequences.integralClosureOfSet (_root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupSequences.integralClosureOfSet S ∪ T) = _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupSequences.integralClosureOfSet (S ∪ T) := by
  refine Set.Subset.antisymm (_root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupSequences.integralClosureOfSet_subset_of_subset ?_) (_root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGluing.integralClosureSet_mono (Set.union_subset_union_left _ (_root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupSequences.subset_integralClosureOfSet S)))
  rintro x (hx | hx)
  · exact _root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGluing.integralClosureSet_mono Set.subset_union_left hx
  · exact _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupSequences.subset_integralClosureOfSet _ (Or.inr hx)

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.SpanProducts.linked_of_monomial_product (C : _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ChainData A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r)) (Y : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r))
    (Gn Gn' : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)) (τ : Fin r → FractionRing A) (hτ0 : ∀ D, τ D ≠ 0)
    {na ny nn : Fin r → ℤ} {ca cy cn : FractionRing A} (hca : ca ≠ 0) (hcy : cy ≠ 0) (hcn : cn ≠ 0)
    (hxa : single na ca ∈ Gn) (hy : single ny cy ∈ Submodule.span Y Gn)
    (hm : (single nn cn : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r) = single na ca * single ny cy)
    (h1 : ∀ g ∈ Gn', g ∈ Submodule.span Y (Set.image2 (· * ·) Gn Gn))
    (h2 : ∀ a ∈ Gn, ∀ b ∈ Gn, a * b ∈ Submodule.span Y Gn')
    (hlink : _root_.Desingularization.FunctorialResolution.LaurentCharts.IsLinkedToSecondChart C (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedGradedBlowup Y Gn ca na) τ) : _root_.Desingularization.FunctorialResolution.LaurentCharts.IsLinkedToSecondChart C (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedGradedBlowup Y Gn' cn nn) τ := by
  classical
  obtain ⟨i, l', g, hgH, hgX, heq, ht⟩ := hlink
  have hX : _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupSequences.integralClosureOfSet (C.secondChartAlgebra i l' : Set (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r)) ⊆ C.secondChartAlgebra i l' := by rw [_root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGluing.refinedChart_eq_integralClosureSet C i l']; exact _root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGluing.integralClosureSet_idem _
  have hA : ∀ a : A, algebraMap A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) a ∈ (C.secondChartAlgebra i l' : Set (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r)) :=
    fun a => (C.secondChartAlgebra i l').algebraMap_mem a
  have hτt : ∀ D, _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.weightTwoMonomial D (τ D)) * _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r (single (-(2 • Pi.single D (1 : ℤ))) (τ D)⁻¹) = 1 := by
    intro D
    rw [← map_mul, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.weightTwoMonomial, single_mul_single, add_neg_cancel, mul_inv_cancel₀ (hτ0 D),
      ← AddMonoidAlgebra.one_def, map_one]
  have hg0 : g ≠ 0 := hgH.elim fun n hn => hn.elim fun c hc => hc.2 ▸ _root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGluing.laurentToMonomialFractionField_single_ne_zero n hc.1
  have hh0 : _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r (single ny cy) * (_root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r (single na ca))⁻¹ ≠ 0 :=
    mul_ne_zero (_root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGluing.laurentToMonomialFractionField_single_ne_zero ny hcy) (inv_ne_zero (_root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGluing.laurentToMonomialFractionField_single_ne_zero na hca))
  have hhH : _root_.Desingularization.FunctorialResolution.LaurentCharts.IsHomogeneousFraction (_root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r (single ny cy) * (_root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r (single na ca))⁻¹) :=
    _root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGluing.isHomogeneous_mul ⟨ny, cy, hcy, rfl⟩ (_root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGluing.isHomogeneous_inv ⟨na, ca, hca, rfl⟩)
  have hh := _root_.Desingularization.FunctorialResolution.LaurentCharts.SpanProducts.mul_inv_mem_image_normalizedGradedBlowup Y Gn na hca hy
  rw [heq, chartPart_eq_integralClosure] at hh
  have htH : ∀ D, _root_.Desingularization.FunctorialResolution.LaurentCharts.IsHomogeneousFraction (_root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r (single (-(2 • Pi.single D (1 : ℤ))) (τ D)⁻¹)) :=
    fun D => ⟨_, _, inv_ne_zero (hτ0 D), rfl⟩
  obtain ⟨g', hg'H, hg'X, hEq, ht'⟩ := _root_.Desingularization.FunctorialResolution.LaurentCharts.SpanProducts.exists_homogeneous_replacing_inv hX hA _ _ hτt hgX hg0 ht hh0 hh _root_.Desingularization.FunctorialResolution.LaurentCharts.IsHomogeneousFraction
    (fun _ _ => _root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGluing.isHomogeneous_mul) _root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGluing.isHomogeneous_one hgH htH hhH
  refine ⟨i, l', g', hg'H, hg'X, ?_, ht'⟩
  rw [_root_.Desingularization.FunctorialResolution.LaurentCharts.SpanProducts.mem_span_of_monomial_product Y Gn Gn' hca hcy hcn hxa hy hm h1 h2, heq, chartPart_eq_integralClosure, chartPart_eq_integralClosure, integralClosure_union_integralClosure, ← hEq]
  congr 3
  rw [mul_inv, inv_inv, mul_comm]

end

end Desingularization.FunctorialResolution.LaurentCharts.SpanProducts.LinkedProducts
