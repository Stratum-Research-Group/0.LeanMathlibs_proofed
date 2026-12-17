import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntPrimeLocalization
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.PieceRings
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.PieceSubschemes
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.PrimeToPUnits
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelRegularity.ModelRings
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelRegularity.NormalSubschemes
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ProductCharts.CoordinateMaps
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ProductCharts.PieceMaps
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedLifting.NodeRing
import Desingularization.LogResolution.ResolutionOverIntegers.ExistenceOfResolution
import Desingularization.LogResolution.ResolutionOverIntegers.ProjectiveModels.NormalizationAndLocalizationAtPrimesSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionOverPerfectFields.ResolutionOverBases
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.PieceSubschemeMaps
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section
section

variable (p : ℕ) [Fact p.Prime] {X : Scheme.{u}} (s : X ⟶ Spec _root_.Desingularization.LogResolution.ExistenceOfResolution.uliftInt.{u}) {m : ℕ} (U : Fin m → X.affineOpens) {R : ℕ}
  (φ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedLifting.NodeRing.{u} p R →+* (∀ i, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntPrimeLocalization p Γ(X, (U i).1))) (e : Fin m → Fin R)
  (he : ∀ i, φ (Ideal.Quotient.mk _ (MvPolynomial.X (Sum.inl (e i)))) = Pi.single i 1) (S : Finset (Fin m))
  (hφ : Function.Surjective φ)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.isOpenImmersion_chartOpen_ι : IsOpenImmersion (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.chartOpen p e S).ι := inferInstance

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.etale_pieceSubschemeMap' : Etale (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.pieceSubschemeMap p s U φ e he S hφ) := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.etale_pieceSubschemeMap p s U φ e he S hφ

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.pieceSubschemeMap_comp_baseChange_apply (z : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.pieceIdealSheaf p U φ e he S).subscheme) :
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.pieceSubschemeMap p s U φ e he S hφ ≫ _root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.fromLocalizationAtPrime s p) z = (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.pieceMap p s U S ≫ _root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.fromLocalizationAtPrime s p) ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.pieceSubschemeIso p U φ e he S hφ).inv z) := by
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.pieceSubschemeMap
  simp only [Category.assoc, Scheme.Hom.comp_apply]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.exists_mem_affineOpen_pieceSubschemeMap (z : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.pieceIdealSheaf p U φ e he S).subscheme) : ∃ i : S, (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.pieceSubschemeMap p s U φ e he S hφ ≫ _root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.fromLocalizationAtPrime s p) z ∈ (U i.1).1 := by
  obtain ⟨i, w, hw⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.exists_mem_range_pieceInclusion p U S ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.pieceSubschemeIso p U φ e he S hφ).inv z)
  refine ⟨i, ?_⟩
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.pieceSubschemeMap_comp_baseChange_apply, ← hw, ← Scheme.Hom.comp_apply, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.pieceInclusion_pieceMap_baseChange, Scheme.Hom.comp_apply]
  have h := (U i.1).2.range_fromSpec
  have h' : (U i.1).2.fromSpec (Spec.map (CommRingCat.ofHom (algebraMap Γ(X, (U i.1).1) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntPrimeLocalization p Γ(X, (U i.1).1)))) w) ∈
      Set.range (U i.1).2.fromSpec := ⟨_, rfl⟩
  rw [h] at h'
  exact h'

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.mem_range_pieceSubschemeMap_comp_baseChange (i : Fin m) (hi : i ∈ S) (w : Spec (CommRingCat.of (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntPrimeLocalization p Γ(X, (U i).1)))) :
    (U i).2.fromSpec (Spec.map (CommRingCat.ofHom (algebraMap Γ(X, (U i).1) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntPrimeLocalization p Γ(X, (U i).1)))) w) ∈
      Set.range (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.pieceSubschemeMap p s U φ e he S hφ ≫ _root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.fromLocalizationAtPrime s p) := by
  refine ⟨(_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.pieceSubschemeIso p U φ e he S hφ).hom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.pieceInclusion p U S ⟨i, hi⟩ w), ?_⟩
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.pieceSubschemeMap_comp_baseChange_apply, ← Scheme.Hom.comp_apply (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.pieceSubschemeIso p U φ e he S hφ).hom, Iso.hom_inv_id]
  rw [← Scheme.Hom.comp_apply (𝟙 _), Category.id_comp, ← Scheme.Hom.comp_apply, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.pieceInclusion_pieceMap_baseChange,
    Scheme.Hom.comp_apply]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.flat_pieceSubscheme_structureMorphism (φa : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedLifting.NodeRing.{u} p R →ₐ[_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p] (∀ i, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntPrimeLocalization p Γ(X, (U i).1)))
    (he' : ∀ i, φa.toRingHom (Ideal.Quotient.mk _ (MvPolynomial.X (Sum.inl (e i)))) = Pi.single i 1)
    (hφa : Function.Surjective φa.toRingHom) [Module.Flat (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.PieceRing p U S)] :
    Flat ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.pieceIdealSheaf p U φa.toRingHom e he' S).subschemeι ≫ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.chartOpen p e S).ι ≫ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelRegularity.modelStructure p R) := by
  have key : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.pieceSubschemeIso p U φa.toRingHom e he' S hφa).hom ≫ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.pieceIdealSheaf p U φa.toRingHom e he' S).subschemeι ≫
      (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.chartOpen p e S).ι ≫ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelRegularity.modelStructure p R = Spec.map (CommRingCat.ofHom (algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.PieceRing p U S))) := by
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.pieceSubschemeIso_hom_subschemeι_assoc, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.pieceToChartOpen_comp_ι_assoc, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ProductCharts.pieceMap, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ProductCharts.specMapToModel, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelRegularity.modelStructure, ← Spec.map_comp]
    congr 1
    ext x i
    change (φa (algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) _ x)) i.1 = _
    rw [AlgHom.commutes]
    rfl
  have hf : Flat ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.pieceSubschemeIso p U φa.toRingHom e he' S hφa).hom ≫ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.pieceIdealSheaf p U φa.toRingHom e he' S).subschemeι ≫
      (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.chartOpen p e S).ι ≫ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelRegularity.modelStructure p R) := by
    rw [key]
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelRegularity.flat_specMap_localInt p _
  have h : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.pieceIdealSheaf p U φa.toRingHom e he' S).subschemeι ≫ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.chartOpen p e S).ι ≫ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelRegularity.modelStructure p R =
      (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.pieceSubschemeIso p U φa.toRingHom e he' S hφa).inv ≫ ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.pieceSubschemeIso p U φa.toRingHom e he' S hφa).hom ≫
        (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.pieceIdealSheaf p U φa.toRingHom e he' S).subschemeι ≫ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.chartOpen p e S).ι ≫ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelRegularity.modelStructure p R) := by simp
  rw [h]
  infer_instance

end
end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.PieceSubschemeMaps
