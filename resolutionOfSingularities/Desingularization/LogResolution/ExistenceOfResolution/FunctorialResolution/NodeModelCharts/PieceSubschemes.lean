import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FlatPullback.IdealComap
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntPrimeLocalization
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.PieceRings
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ProductCharts.CoordinateMaps
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ProductCharts.PieceMaps
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedLifting.NodeRing
import Desingularization.LogResolution.ResolutionOverIntegers.ExistenceOfResolution
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.EmbeddedSetupSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.ProjectiveModels.NormalizationAndLocalizationAtPrimesSupplement
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.PieceSubschemes
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial

universe u

section
section

variable (p : ℕ) [Fact p.Prime] {X : Scheme.{u}} (s : X ⟶ Spec _root_.Desingularization.LogResolution.ExistenceOfResolution.uliftInt.{u}) {m : ℕ} (U : Fin m → X.affineOpens) {R : ℕ}
  (φ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedLifting.NodeRing.{u} p R →+* (∀ i, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntPrimeLocalization p Γ(X, (U i).1))) (e : Fin m → Fin R)
  (he : ∀ i, φ (Ideal.Quotient.mk _ (MvPolynomial.X (Sum.inl (e i)))) = Pi.single i 1) (S : Finset (Fin m))

noncomputable abbrev _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.chartOpen : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.affineSpaceProdNode.{u} p R).Opens := (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.affineSpaceProdNode.{u} p R).basicOpen (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ProductCharts.sumOfCoordinates e S)

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.pieceToChartOpen : Spec (CommRingCat.of (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.PieceRing p U S)) ⟶ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.chartOpen p e S).toScheme :=
  IsOpenImmersion.lift (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.chartOpen p e S).ι (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ProductCharts.pieceMap φ S)
    (by rw [Scheme.Opens.range_ι]; exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ProductCharts.range_pieceMap_subset_basicOpen φ e he le_rfl)

@[reassoc]
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.pieceToChartOpen_comp_ι : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.pieceToChartOpen p U φ e he S ≫ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.chartOpen p e S).ι = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ProductCharts.pieceMap φ S := IsOpenImmersion.lift_fac _ _ _

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.range_pieceToChartOpen : Set.range (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.pieceToChartOpen p U φ e he S) = (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.chartOpen p e S).ι ⁻¹' Set.range (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ProductCharts.pieceMap φ S) := by
  ext y
  constructor
  · rintro ⟨z, rfl⟩
    exact ⟨z, by rw [← Scheme.Hom.comp_apply, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.pieceToChartOpen_comp_ι]⟩
  · rintro ⟨z, hz⟩
    refine ⟨z, (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.chartOpen p e S).ι.isOpenEmbedding.injective ?_⟩
    rw [← Scheme.Hom.comp_apply, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.pieceToChartOpen_comp_ι, hz]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.isClosedImmersion_pieceToChartOpen (hφ : Function.Surjective φ) : IsClosedImmersion (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.pieceToChartOpen p U φ e he S) := by
  have hc : IsClosedImmersion (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ProductCharts.pieceMap φ S) := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ProductCharts.pieceMap_isClosedImmersion φ hφ S
  have : IsPreimmersion (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.pieceToChartOpen p U φ e he S ≫ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.chartOpen p e S).ι) := by rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.pieceToChartOpen_comp_ι]; infer_instance
  have : IsPreimmersion (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.pieceToChartOpen p U φ e he S) := IsPreimmersion.of_comp _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.chartOpen p e S).ι
  refine IsClosedImmersion.of_isPreimmersion _ ?_
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.range_pieceToChartOpen]
  exact (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ProductCharts.pieceMap φ S).isClosedEmbedding.isClosed_range.preimage (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.chartOpen p e S).ι.continuous

include U φ he in
noncomputable abbrev _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.pieceIdealSheaf : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.chartOpen p e S).toScheme.IdealSheafData := (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.pieceToChartOpen p U φ e he S).ker

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.pieceSubschemeIso (hφ : Function.Surjective φ) : Spec (CommRingCat.of (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.PieceRing p U S)) ≅ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.pieceIdealSheaf p U φ e he S).subscheme :=
  @asIso _ _ _ _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.pieceToChartOpen p U φ e he S).toImage (by have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.isClosedImmersion_pieceToChartOpen p U φ e he S hφ; infer_instance)

@[reassoc]
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.pieceSubschemeIso_hom_subschemeι (hφ : Function.Surjective φ) :
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.pieceSubschemeIso p U φ e he S hφ).hom ≫ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.pieceIdealSheaf p U φ e he S).subschemeι = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.pieceToChartOpen p U φ e he S :=
  (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.pieceToChartOpen p U φ e he S).toImage_imageι

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.pieceSubschemeMap (hφ : Function.Surjective φ) : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.pieceIdealSheaf p U φ e he S).subscheme ⟶ _root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.localizationAtPrime s p :=
  (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.pieceSubschemeIso p U φ e he S hφ).inv ≫ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.pieceMap p s U S

instance _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.etale_pieceSubschemeMap (hφ : Function.Surjective φ) : Etale (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.pieceSubschemeMap p s U φ e he S hφ) := by
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.pieceSubschemeMap; infer_instance

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.isAffine_pieceSubscheme (hφ : Function.Surjective φ) : IsAffine (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.pieceIdealSheaf p U φ e he S).subscheme :=
  IsAffine.of_isIso (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.pieceSubschemeIso p U φ e he S hφ).inv

section

variable [IsLocallyNoetherian X] (hφ : Function.Surjective φ)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.flat_pieceSubschemeMap_comp_baseChange : Flat (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.pieceSubschemeMap p s U φ e he S hφ ≫ _root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.fromLocalizationAtPrime s p) := by
  have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.flat_pieceMap_comp_baseChange p s U S
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.pieceSubschemeMap; rw [Category.assoc]; infer_instance

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.quasiCompact_pieceSubschemeMap_comp_baseChange : QuasiCompact (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.pieceSubschemeMap p s U φ e he S hφ ≫ _root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.fromLocalizationAtPrime s p) := by
  have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.quasiCompact_pieceMap_comp_baseChange p s U S
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.pieceSubschemeMap; rw [Category.assoc]; infer_instance

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.quasiCompact_pieceSubschemeMap : QuasiCompact (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.pieceSubschemeMap p s U φ e he S hφ) := by
  have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.quasiCompact_pieceSubschemeMap_comp_baseChange p s U φ e he S hφ
  exact QuasiCompact.of_comp _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.fromLocalizationAtPrime s p)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.isIso_stalkMap_pieceSubschemeMap_comp_baseChange (z : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.pieceIdealSheaf p U φ e he S).subscheme) :
    IsIso ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.pieceSubschemeMap p s U φ e he S hφ ≫ _root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.fromLocalizationAtPrime s p).stalkMap z) := by
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.pieceSubschemeMap
  rw [Category.assoc, Scheme.Hom.stalkMap_comp]
  have h1 := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.isIso_stalkMap_pieceMap_comp_baseChange p s U S ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.pieceSubschemeIso p U φ e he S hφ).inv z)
  have h2 : IsIso ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.pieceSubschemeIso p U φ e he S hφ).inv.stalkMap z) :=
    (IsOpenImmersion.iff_isIso_stalkMap.mp inferInstance).2 _
  exact IsIso.comp_isIso' h1 h2

end

section

variable (hφ : Function.Surjective φ) (π : X.IdealSheafData) (t : ∀ i, Γ(X, (U i).1))
  (hgen : ∀ i, π.ideal (U i) = Ideal.span {t i})
  (hT : φ (Ideal.Quotient.mk _ (MvPolynomial.X (Sum.inr 0))) = fun i => algebraMap _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntPrimeLocalization p Γ(X, (U i).1)) (t i))

include hT in
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.chartPiece_globalSections_coord_zero : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ProductCharts.pieceMap φ S).appTop (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.affineSpaceProdNode.coord p R 0) =
    (Scheme.ΓSpecIso (CommRingCat.of (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.PieceRing p U S))).inv (fun i => algebraMap _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntPrimeLocalization p Γ(X, (U i.1).1)) (t i.1)) := by
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ProductCharts.pieceMap, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ProductCharts.specMapToModel_modelCoordinate]
  congr 1
  show _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ProductCharts.piRestrict _ S (φ (Ideal.Quotient.mk _ (MvPolynomial.X (Sum.inr 0)))) = _
  rw [hT]; rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.pieceSubschemeIso_inv_coord_zero : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.pieceSubschemeIso p U φ e he S hφ).inv.appTop ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ProductCharts.pieceMap φ S).appTop (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.affineSpaceProdNode.coord p R 0)) =
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.pieceIdealSheaf p U φ e he S).subschemeι.appTop ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.chartOpen p e S).ι.appTop (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.affineSpaceProdNode.coord p R 0)) := by
  rw [← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop]
  have : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.pieceSubschemeIso p U φ e he S hφ).inv ≫ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ProductCharts.pieceMap φ S = (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.pieceIdealSheaf p U φ e he S).subschemeι ≫ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.chartOpen p e S).ι := by
    rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.pieceToChartOpen_comp_ι p U φ e he S, ← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.pieceSubschemeIso_hom_subschemeι p U φ e he S hφ]; simp
  rw [this, Scheme.Hom.comp_appTop, CommRingCat.comp_apply]

include hgen hT in
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.comap_pieceSubschemeMap_eq_span : π.comap (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.pieceSubschemeMap p s U φ e he S hφ ≫ _root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.fromLocalizationAtPrime s p) = Scheme.IdealSheafData.ofIdealTop
    (Ideal.span {(_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.pieceIdealSheaf p U φ e he S).subschemeι.appTop ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.chartOpen p e S).ι.appTop (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.affineSpaceProdNode.coord p R 0))}) := by
  have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.isAffine_pieceSubscheme p U φ e he S hφ
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.pieceSubschemeMap, Category.assoc, Scheme.IdealSheafData.comap_comp, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.comap_pieceMap_eq_span p s U S π t hgen, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FlatPullback.comap_ideal_sheaf_of_top_ideal,
    Ideal.map_span, Set.image_singleton, ← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.chartPiece_globalSections_coord_zero p U φ S t hT]
  congr 2
  exact congrArg _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.pieceSubschemeIso_inv_coord_zero p U φ e he S hφ)

include hgen hT in
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.mem_support_iff_mem_zeroLocus_coord_zero (z : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.pieceIdealSheaf p U φ e he S).subscheme) :
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.pieceSubschemeMap p s U φ e he S hφ ≫ _root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.fromLocalizationAtPrime s p) z ∈ (π.support : Set X) ↔
      (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.pieceIdealSheaf p U φ e he S).subschemeι z ∈ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.chartOpen p e S).toScheme.zeroLocus (U := ⊤) {(_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.chartOpen p e S).ι.appTop (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.affineSpaceProdNode.coord p R 0)} := by
  have h := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.comap_pieceSubschemeMap_eq_span p s U φ e he S hφ π t hgen hT
  have h2 : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.pieceSubschemeMap p s U φ e he S hφ ≫ _root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.fromLocalizationAtPrime s p) z ∈ (π.support : Set X) ↔
      z ∈ ((π.comap (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.pieceSubschemeMap p s U φ e he S hφ ≫ _root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.fromLocalizationAtPrime s p)).support : Set _) := by
    rw [Scheme.IdealSheafData.support_comap]; rfl
  rw [h2, h, Scheme.IdealSheafData.coe_support_ofIdealTop, Scheme.zeroLocus_span, Scheme.mem_zeroLocus_iff,
    Scheme.mem_zeroLocus_iff]
  simp only [Set.mem_singleton_iff, forall_eq]
  rw [← Scheme.preimage_basicOpen_top]
  rfl

end

end
end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.PieceSubschemes
