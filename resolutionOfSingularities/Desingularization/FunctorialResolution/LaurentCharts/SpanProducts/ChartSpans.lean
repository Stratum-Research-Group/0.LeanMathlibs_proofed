import Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebraGradings
import Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupSequences.IntegralClosureOfSets
import Desingularization.FunctorialResolution.LaurentCharts.ChartOverlaps.DegreeZeroSaturation
import Desingularization.FunctorialResolution.LaurentCharts.Definitions
import Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.MonomialFractionField
import Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGluing.GluingHomogeneousElements
import Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGluing.GluingIntegralClosures
import Desingularization.FunctorialResolution.LaurentCharts.SpanProducts.ProductLinks
namespace Desingularization.FunctorialResolution.LaurentCharts.SpanProducts.ChartSpans
universe u

section

open AddMonoidAlgebra

section

variable {A : Type u} [CommRing A] [IsDomain A] {r : ℕ} {k : Type u} [Field k] [Algebra k (FractionRing A)]

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.SpanProducts.image_normalizedGradedBlowup_eq (R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)) (G : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)) {c : FractionRing A}
    (n : Fin r → ℤ) (hc : c ≠ 0) :
    _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r '' (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedGradedBlowup R G c n : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)) =
      _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupSequences.integralClosureOfSet (_root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r '' ((R : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)) ∪ (fun g => g * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse c n) '' G)) := by
  rw [_root_.Desingularization.FunctorialResolution.LaurentCharts.image_normalizedGradedBlowup_eq k A r (_root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r) _root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGluing.laurentToMonomialFractionField_injective _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField_constant _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField_laurentVariable_mul R G c n hc]
  exact _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupSequences.setOf_isIntegral_adjoin_int_eq _

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.SpanProducts.integralClosure_image_normalizedGradedBlowup_subset (R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)) (G : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)) {c : FractionRing A}
    (n : Fin r → ℤ) (hc : c ≠ 0) :
    _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupSequences.integralClosureOfSet (_root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r '' (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedGradedBlowup R G c n : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r))) ⊆ _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r '' (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedGradedBlowup R G c n : Set _) := by
  rw [_root_.Desingularization.FunctorialResolution.LaurentCharts.SpanProducts.image_normalizedGradedBlowup_eq R G n hc]; exact _root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGluing.integralClosureSet_idem _

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.SpanProducts.laurentToMonomialFractionField_mul_monomialInv {c : FractionRing A} (n : Fin r → ℤ) (hc : c ≠ 0) (g : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r) :
    _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r (g * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse c n) = _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r g * (_root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r (single n c))⁻¹ := by
  rw [map_mul, _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupSequences.laurentToMonomialFractionField_monomialInverse c n hc, Ring.inverse_eq_inv']

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.SpanProducts.mul_inv_mem_image_normalizedGradedBlowup (R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)) (G : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)) {c : FractionRing A}
    (n : Fin r → ℤ) (hc : c ≠ 0) {z : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r} (hz : z ∈ Submodule.span R G) :
    _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r z * (_root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r (single n c))⁻¹ ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r '' (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedGradedBlowup R G c n : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)) := by
  refine ⟨z * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse c n, ?_, _root_.Desingularization.FunctorialResolution.LaurentCharts.SpanProducts.laurentToMonomialFractionField_mul_monomialInv n hc z⟩
  induction hz using Submodule.span_induction with
  | mem y hy => exact _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartOverlaps.mul_monomialInverse_mem_normalizedGradedBlowup R c n hy
  | zero => rw [zero_mul]; exact Subalgebra.zero_mem _
  | add a b _ _ ha hb => rw [add_mul]; exact Subalgebra.add_mem _ ha hb
  | smul a y _ hy =>
    rw [Subalgebra.smul_def, smul_eq_mul, mul_assoc]
    exact Subalgebra.mul_mem _ (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChartOverlaps.le_normalizedGradedBlowup R G c n a.2) hy

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.SpanProducts.mul_mem_span_image2_mul {R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)} {G : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)}
    {b y : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r} (hb : b ∈ G) (hy : y ∈ Submodule.span R G) :
    b * y ∈ Submodule.span R (Set.image2 (· * ·) G G) := by
  induction hy using Submodule.span_induction with
  | mem y0 hy0 => exact Submodule.subset_span ⟨b, hb, y0, hy0, rfl⟩
  | zero => rw [mul_zero]; exact Submodule.zero_mem _
  | add a c _ _ ha hc => rw [mul_add]; exact Submodule.add_mem _ ha hc
  | smul a y _ hy =>
    have e : b * (a • y) = a • (b * y) := by rw [Subalgebra.smul_def, Subalgebra.smul_def]; ring
    rw [e]; exact Submodule.smul_mem _ _ hy

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.SpanProducts.mem_span_of_monomial_product (Y : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)) (Gn Gn' : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r))
    {na ny nn : Fin r → ℤ} {ca cy cn : FractionRing A} (hca : ca ≠ 0) (hcy : cy ≠ 0) (hcn : cn ≠ 0)
    (hxa : single na ca ∈ Gn) (hy : single ny cy ∈ Submodule.span Y Gn)
    (hm : (single nn cn : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r) = single na ca * single ny cy)
    (h1 : ∀ g ∈ Gn', g ∈ Submodule.span Y (Set.image2 (· * ·) Gn Gn))
    (h2 : ∀ a ∈ Gn, ∀ b ∈ Gn, a * b ∈ Submodule.span Y Gn') :
    _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r '' (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedGradedBlowup Y Gn' cn nn : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)) =
      _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupSequences.integralClosureOfSet (_root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r '' (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedGradedBlowup Y Gn ca na : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)) ∪
        {_root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r (single na ca) * (_root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r (single ny cy))⁻¹}) := by
  set xa := _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r (single na ca) with hxadef
  set yy := _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r (single ny cy) with hyydef
  have hxa0 : xa ≠ 0 := _root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGluing.laurentToMonomialFractionField_single_ne_zero na hca
  have hyy0 : yy ≠ 0 := _root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGluing.laurentToMonomialFractionField_single_ne_zero ny hcy
  have hm' : _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r (single nn cn) = xa * yy := by rw [hm, map_mul]
  set Cha := _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r '' (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedGradedBlowup Y Gn ca na : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)) with hChadef
  set Ch' := _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r '' (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedGradedBlowup Y Gn' cn nn : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)) with hCh'def
  have hCha : _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupSequences.integralClosureOfSet Cha ⊆ Cha := _root_.Desingularization.FunctorialResolution.LaurentCharts.SpanProducts.integralClosure_image_normalizedGradedBlowup_subset Y Gn na hca
  have hCh' : _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupSequences.integralClosureOfSet Ch' ⊆ Ch' := _root_.Desingularization.FunctorialResolution.LaurentCharts.SpanProducts.integralClosure_image_normalizedGradedBlowup_subset Y Gn' nn hcn
  have hYa : ∀ w ∈ Y, _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r w ∈ Cha := fun w hw => ⟨w, _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartOverlaps.le_normalizedGradedBlowup Y Gn ca na hw, rfl⟩
  have hY' : ∀ w ∈ Y, _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r w ∈ Ch' := fun w hw => ⟨w, _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartOverlaps.le_normalizedGradedBlowup Y Gn' cn nn hw, rfl⟩
  have hsp' : ∀ z ∈ Submodule.span Y Gn', _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r z * (xa * yy)⁻¹ ∈ Ch' := fun z hz => by
    rw [← hm']; exact _root_.Desingularization.FunctorialResolution.LaurentCharts.SpanProducts.mul_inv_mem_image_normalizedGradedBlowup Y Gn' nn hcn hz
  have hsq : ∀ z ∈ Submodule.span Y (Set.image2 (· * ·) Gn Gn), z ∈ Submodule.span Y Gn' := by
    intro z hz
    refine Submodule.span_le.2 ?_ hz
    rintro _ ⟨a, ha, b, hb, rfl⟩
    exact h2 a ha b hb
  refine Set.Subset.antisymm ?_ ?_
  · rw [hCh'def, _root_.Desingularization.FunctorialResolution.LaurentCharts.SpanProducts.image_normalizedGradedBlowup_eq Y Gn' nn hcn]
    refine _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupSequences.integralClosureOfSet_subset_of_subset ?_
    have hq : ∀ z ∈ Submodule.span Y (Set.image2 (· * ·) Gn Gn), _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r z * xa⁻¹ * xa⁻¹ ∈ Cha := by
      intro z hz
      induction hz using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨a, ha, b, hb, rfl⟩ := hy
        have e : _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r (a * b) * xa⁻¹ * xa⁻¹ = (_root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r a * xa⁻¹) * (_root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r b * xa⁻¹) := by
          rw [map_mul]; ring
        rw [e]
        exact _root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGluing.mul_mem_of_integralClosureSet_subset hCha (_root_.Desingularization.FunctorialResolution.LaurentCharts.SpanProducts.mul_inv_mem_image_normalizedGradedBlowup Y Gn na hca (Submodule.subset_span ha))
          (_root_.Desingularization.FunctorialResolution.LaurentCharts.SpanProducts.mul_inv_mem_image_normalizedGradedBlowup Y Gn na hca (Submodule.subset_span hb))
      | zero => rw [map_zero, zero_mul, zero_mul]; exact hCha (_root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGluing.zero_mem_integralClosureSet _)
      | add a b _ _ ha hb =>
        rw [map_add, add_mul, add_mul]; exact _root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGluing.add_mem_of_integralClosureSet_subset hCha ha hb
      | smul a y _ hy =>
        rw [Subalgebra.smul_def, smul_eq_mul, map_mul, mul_assoc, mul_assoc, ← mul_assoc (_root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r y)]
        exact _root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGluing.mul_mem_of_integralClosureSet_subset hCha (hYa _ a.2) hy
    rintro _ ⟨z, hz | ⟨g, hg, rfl⟩, rfl⟩
    · exact _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupSequences.subset_integralClosureOfSet _ (Or.inl (hYa z hz))
    · rw [_root_.Desingularization.FunctorialResolution.LaurentCharts.SpanProducts.laurentToMonomialFractionField_mul_monomialInv nn hcn, hm']
      have e : _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r g * (xa * yy)⁻¹ = (_root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r g * xa⁻¹ * xa⁻¹) * (xa * yy⁻¹) := by
        field_simp
      rw [e]
      exact _root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGluing.mul_mem_integralClosureSet (_root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupSequences.subset_integralClosureOfSet _ (Or.inl (hq g (h1 g hg)))) (_root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupSequences.subset_integralClosureOfSet _ (Or.inr rfl))
  · refine fun z hz => hCh' (_root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupSequences.integralClosureOfSet_subset_of_subset ?_ hz)
    rintro w (hw | hw)
    · refine _root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGluing.integralClosureSet_mono (fun x hx => hx) ?_
      have hsub : Cha ⊆ _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupSequences.integralClosureOfSet Ch' := by
        rw [hChadef, _root_.Desingularization.FunctorialResolution.LaurentCharts.SpanProducts.image_normalizedGradedBlowup_eq Y Gn na hca]
        refine _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupSequences.integralClosureOfSet_subset_of_subset ?_
        rintro _ ⟨x, hx | ⟨b, hb, rfl⟩, rfl⟩
        · exact _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupSequences.subset_integralClosureOfSet _ (hY' x hx)
        · rw [_root_.Desingularization.FunctorialResolution.LaurentCharts.SpanProducts.laurentToMonomialFractionField_mul_monomialInv na hca]
          have e : _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r b * xa⁻¹ = _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r (b * single ny cy) * (xa * yy)⁻¹ := by
            rw [map_mul, ← hyydef]; field_simp
          rw [e]
          exact _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupSequences.subset_integralClosureOfSet _ (hsp' _ (hsq _ (_root_.Desingularization.FunctorialResolution.LaurentCharts.SpanProducts.mul_mem_span_image2_mul hb hy)))
      exact hsub hw
    · rw [Set.mem_singleton_iff] at hw
      rw [hw]
      have e : xa * yy⁻¹ = _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r (single na ca * single na ca) * (xa * yy)⁻¹ := by
        rw [map_mul, ← hxadef]; field_simp
      rw [e]
      exact _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupSequences.subset_integralClosureOfSet _ (hsp' _ (hsq _ (Submodule.subset_span ⟨_, hxa, _, hxa, rfl⟩)))

end

end

end Desingularization.FunctorialResolution.LaurentCharts.SpanProducts.ChartSpans
