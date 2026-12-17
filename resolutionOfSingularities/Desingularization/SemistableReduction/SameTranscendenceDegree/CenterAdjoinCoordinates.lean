import Desingularization.SemistableReduction.SameTranscendenceDegree.AdjoinUnitAndCoords
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.GoodCharts.UnitAndCoordinateAdjunction
open Desingularization.SemistableReduction.LocalMonomialization

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}
variable {l : IntermediateField k Ω} (S : MonomialChart w l)

theorem mem_localRing_of_isStandardEtale {θ : Ω} {G : (MvPolynomial S.CoordinateIndex k)[X]} (hG : S.IsStandardEtale θ G) : θ ∈ S.R := by
  rw [hG.2.2.2.2]; exact le_localizationAtCenterSubalgebra _ (Algebra.subset_adjoin (Set.mem_insert _ _))

theorem mem_adjoin_coordinates_of_isStandardEtale {θ : Ω} {G : (MvPolynomial S.CoordinateIndex k)[X]} (hG : S.IsStandardEtale θ G) {f : Ω} (hf : f ∈ l) :
    f ∈ IntermediateField.adjoin k (insert θ (Set.range S.coordinates)) := by
  have hR : S.R ≤ (IntermediateField.adjoin k (insert θ (Set.range S.coordinates))).toSubalgebra := by
    rw [hG.2.2.2.2]; exact localizationAtCenterSubalgebra_le_intermediateField (IntermediateField.algebra_adjoin_le_adjoin k _)
  obtain ⟨g, hg, h, hh, -, rfl⟩ := S.exists_eq_div hf
  exact div_mem (hR hg) (hR hh)

theorem valuation_le_one_of_mem_center_sup_adjoin (hw : ImmediateExtensions.IsTrivialOnBase k Ω w) {ζ θ θ1 : Ω} {x' : Fin S.r → Ω} (hζ : w ζ = 1)
    (hx : ∀ i, w (x' i) < 1) (hθ : w θ ≤ 1) (hθ1 : w θ1 ≤ 1) :
    ∀ f ∈ localizationAtCenterSubalgebra w (adjoinUnitAndCoords ζ x' ⊔ Algebra.adjoin k (insert θ (insert θ1 (Set.range S.coordinates)))), w f ≤ 1 :=
  valuation_le_one_of_mem_localizationAtCenterSubalgebra (valuation_le_one_of_mem_sup_adjoin hw (valuation_le_one_of_mem_adjoinUnitAndCoords hw hζ hx) (by
    rintro z (rfl | rfl | ⟨i, rfl⟩)
    exacts [hθ, hθ1, S.valuation_le_one (S.coordinates_mem i)]))

theorem adjoin_coordsWithX_zero_le_adjoin_coordinates (θ θ1 : Ω) :
    Algebra.adjoin k (insert θ1 (Set.range (coordsWithX S 0))) ≤
      Algebra.adjoin k (insert θ (insert θ1 (Set.range S.coordinates))) := by
  refine Algebra.adjoin_le ?_
  rintro z (rfl | ⟨i, rfl⟩)
  · exact Algebra.subset_adjoin (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
  · rcases i with i | i
    · exact zero_mem _
    · exact Algebra.subset_adjoin (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ ⟨Sum.inr i, rfl⟩))

theorem center_sup_adjoinUnitAndCoords_le_center_sup (ζ θ θ1 : Ω) (x' : Fin S.r → Ω) :
    localizationAtCenterSubalgebra w (Algebra.adjoin k (insert θ1 (Set.range (coordsWithX S 0)))) ⊔ adjoinUnitAndCoords ζ x' ≤
      localizationAtCenterSubalgebra w (adjoinUnitAndCoords ζ x' ⊔ Algebra.adjoin k (insert θ (insert θ1 (Set.range S.coordinates)))) :=
  sup_le (localizationAtCenterSubalgebra_mono ((adjoin_coordsWithX_zero_le_adjoin_coordinates S θ θ1).trans le_sup_right)) (le_sup_left.trans (le_localizationAtCenterSubalgebra _))

theorem center_adjoin_coordsWithX_zero_le_adjoin (θ1 : Ω) (x' : Fin S.r → Ω) :
    localizationAtCenterSubalgebra w (Algebra.adjoin k (insert θ1 (Set.range (coordsWithX S 0)))) ≤
      (IntermediateField.adjoin k (insert θ1 (Set.range (coordsWithX S x')))).toSubalgebra := by
  refine localizationAtCenterSubalgebra_le_intermediateField (Algebra.adjoin_le ?_)
  rintro z (rfl | ⟨i, rfl⟩)
  · exact IntermediateField.subset_adjoin k _ (Set.mem_insert _ _)
  · rcases i with i | i
    · exact zero_mem (IntermediateField.adjoin k (insert θ1 (Set.range (coordsWithX S x'))))
    · exact IntermediateField.subset_adjoin k _ (Set.mem_insert_of_mem _ ⟨Sum.inr i, rfl⟩)

theorem adjoin_coords_le_adjoin_coordsWithX (θ1 : Ω) (x' : Fin S.r → Ω) :
    Algebra.adjoin k (Set.range x') ≤
      (IntermediateField.adjoin k (insert θ1 (Set.range (coordsWithX S x')))).toSubalgebra := by
  refine Algebra.adjoin_le ?_
  rintro z ⟨i, rfl⟩
  exact IntermediateField.subset_adjoin k _ (Set.mem_insert_of_mem _ ⟨Sum.inl i, rfl⟩)

theorem essFiniteType_adjoin_coordsWithX (θ1 : Ω) (x' : Fin S.r → Ω) :
    Algebra.EssFiniteType k (IntermediateField.adjoin k (insert θ1 (Set.range (coordsWithX S x')))) := by
  have hfin : (insert θ1 (Set.range (coordsWithX S x'))).Finite := (Set.finite_range _).insert θ1
  exact IntermediateField.essFiniteType_iff.2 ⟨hfin.toFinset, by rw [Set.Finite.coe_toFinset]⟩

theorem isIntegral_adjoin_root_coordsWithX {θ1 : Ω} {G : (MvPolynomial S.CoordinateIndex k)[X]} (hG : G.Monic)
    (hθ1 : (specializeCoeffs G (coordsWithX S 0)).eval θ1 = 0) (x' : Fin S.r → Ω) :
    ∀ a ∈ IntermediateField.adjoin k (insert θ1 (Set.range (coordsWithX S x'))),
      IsIntegral (IntermediateField.adjoin k (Set.range (coordsWithX S x'))) a := by
  refine isIntegral_of_mem_adjoin_of_isIntegral _ _ ?_
  rintro z (rfl | hz)
  · refine isIntegral_of_root_specializeCoeffs_of_monic _ G (coordsWithX S 0) hG (Algebra.adjoin_le ?_) hθ1
    rintro z ⟨i, rfl⟩
    rcases i with i | i
    · exact zero_mem (IntermediateField.adjoin k (Set.range (coordsWithX S x')))
    · exact IntermediateField.subset_adjoin k _ ⟨Sum.inr i, rfl⟩
  · exact PotentialDecrease.isIntegral_of_mem (IntermediateField.subset_adjoin k _ hz)

end Desingularization.SemistableReduction.GoodCharts.UnitAndCoordinateAdjunction
