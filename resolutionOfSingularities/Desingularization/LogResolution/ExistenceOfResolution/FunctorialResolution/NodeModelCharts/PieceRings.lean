import Desingularization.HironakaResolution.Blowup.AffineBlowupCartier
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FlatChartRestriction.FlatChartRestriction
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FlatPullback.IdealComap
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntPrimeLocalization
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.EtaleBaseChange
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.LocalizedAffineCharts
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelRegularity.FlatnessOnCovers
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ProductCharts.CoordinateMaps
import Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.ProjectiveBlowup.SpecIdealSheafComap
import Desingularization.LogResolution.ResolutionOverIntegers.ExistenceOfResolution
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.NormalizedBlowupComposition.GeneratorLocusAffine
import Desingularization.LogResolution.ResolutionOverIntegers.ProjectiveModels.NormalizationAndLocalizationAtPrimesSupplement
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.PieceRings
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section
section

variable (p : ℕ) [Fact p.Prime] {X : Scheme.{u}} (s : X ⟶ Spec _root_.Desingularization.LogResolution.ExistenceOfResolution.uliftInt.{u}) {m : ℕ} (U : Fin m → X.affineOpens)
  (S : Finset (Fin m))

noncomputable abbrev _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.pieceRingFamily : ULift.{u} S → CommRingCat.{u} := fun i => CommRingCat.of (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntPrimeLocalization p Γ(X, (U i.down.1).1))

abbrev _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.PieceRing : Type u := ∀ i : S, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntPrimeLocalization p Γ(X, (U i.1).1)

abbrev _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.PieceRingULift : Type u := ∀ i : ULift.{u} S, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntPrimeLocalization p Γ(X, (U i.down.1).1)

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.pieceRingEquiv : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.PieceRingULift p U S ≃+* _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.PieceRing p U S where
  toFun b i := b (ULift.up i)
  invFun b i := b i.down
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

instance _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.instFiniteULiftSubtypeFinset : Finite (ULift.{u} S) := inferInstance

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.pieceMap : Spec (CommRingCat.of (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.PieceRing p U S)) ⟶ _root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.localizationAtPrime s p :=
  Spec.map (CommRingCat.ofHom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.pieceRingEquiv p U S).toRingHom) ≫ inv (sigmaSpec (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.pieceRingFamily p U S)) ≫
    Sigma.desc (fun i : ULift.{u} S => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.localizedAffineChart p s (U i.down.1))

noncomputable abbrev _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.pieceInclusion (i : S) : Spec (CommRingCat.of (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntPrimeLocalization p Γ(X, (U i.1).1))) ⟶ Spec (CommRingCat.of (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.PieceRing p U S)) :=
  Spec.map (CommRingCat.ofHom (Pi.evalRingHom (fun i : S => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntPrimeLocalization p Γ(X, (U i.1).1)) i))

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.pieceInclusion_specPieceRingEquiv (i : S) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.pieceInclusion p U S i ≫ Spec.map (CommRingCat.ofHom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.pieceRingEquiv p U S).toRingHom) =
    Sigma.ι _ (ULift.up i) ≫ sigmaSpec (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.pieceRingFamily p U S) := by
  rw [ι_sigmaSpec, ← Spec.map_comp]; rfl

@[reassoc]
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.pieceInclusion_pieceMap (i : S) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.pieceInclusion p U S i ≫ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.pieceMap p s U S = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.localizedAffineChart p s (U i.1) := by
  calc _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.pieceInclusion p U S i ≫ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.pieceMap p s U S =
      (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.pieceInclusion p U S i ≫ Spec.map (CommRingCat.ofHom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.pieceRingEquiv p U S).toRingHom)) ≫ inv (sigmaSpec (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.pieceRingFamily p U S)) ≫
        Sigma.desc (fun i : ULift.{u} S => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.localizedAffineChart p s (U i.down.1)) := by
        rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.pieceMap]; simp only [Category.assoc]
    _ = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.localizedAffineChart p s (U i.1) := by rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.pieceInclusion_specPieceRingEquiv, Category.assoc, IsIso.hom_inv_id_assoc, Sigma.ι_desc]

instance _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.isIso_spec_pieceRingEquiv : IsIso (Spec.map (CommRingCat.ofHom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.pieceRingEquiv p U S).toRingHom)) :=
  inferInstanceAs (IsIso (Spec.map (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.pieceRingEquiv p U S).toCommRingCatIso.hom))

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.exists_mem_range_pieceInclusion (y : Spec (CommRingCat.of (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.PieceRing p U S))) : ∃ i, y ∈ Set.range (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.pieceInclusion p U S i) := by
  set E := Spec.map (CommRingCat.ofHom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.pieceRingEquiv p U S).toRingHom)
  obtain ⟨⟨⟨i⟩, x⟩, hx⟩ := (sigmaMk (fun i : ULift.{u} S => Spec (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.pieceRingFamily p U S i))).surjective
    ((inv (sigmaSpec (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.pieceRingFamily p U S))) (E y))
  refine ⟨i, x, ?_⟩
  rw [sigmaMk_mk] at hx
  have h1 : E (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.pieceInclusion p U S i x) = E y := by
    rw [← Scheme.Hom.comp_apply, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.pieceInclusion_specPieceRingEquiv, Scheme.Hom.comp_apply, hx, ← Scheme.Hom.comp_apply, IsIso.inv_hom_id]
    rfl
  have h2 : (E ≫ inv E) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.pieceInclusion p U S i x) = (E ≫ inv E) y := by
    rw [Scheme.Hom.comp_apply, Scheme.Hom.comp_apply, h1]
  rw [IsIso.hom_inv_id] at h2
  exact h2

instance _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.etale_pieceMap : Etale (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.pieceMap p s U S) := by
  have : Etale (Sigma.desc (fun i : ULift.{u} S => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.localizedAffineChart p s (U i.down.1))) :=
    IsZariskiLocalAtSource.sigmaDesc (P := @Etale) (fun i => inferInstance)
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.pieceMap; infer_instance

@[reassoc]
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.pieceInclusion_pieceMap_baseChange (i : S) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.pieceInclusion p U S i ≫ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.pieceMap p s U S ≫ _root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.fromLocalizationAtPrime s p =
    Spec.map (CommRingCat.ofHom (algebraMap Γ(X, (U i.1).1) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntPrimeLocalization p Γ(X, (U i.1).1)))) ≫ (U i.1).2.fromSpec := by
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.pieceInclusion_pieceMap_assoc, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.localizedAffineChart_comp_baseChange]

section

variable [IsLocallyNoetherian X]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.flat_pieceMap_comp_baseChange : Flat (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.pieceMap p s U S ≫ _root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.fromLocalizationAtPrime s p) :=
  _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelRegularity.flat_of_openCover (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.pieceMap p s U S ≫ _root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.fromLocalizationAtPrime s p) (fun i : S => Spec (CommRingCat.of (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntPrimeLocalization p Γ(X, (U i.1).1))))
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.pieceInclusion p U S) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.exists_mem_range_pieceInclusion p U S) (fun i => by
      rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.pieceInclusion_pieceMap_baseChange]
      have := (U i.1).2.isOpenImmersion_fromSpec
      exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelRegularity.flat_specLocalization_comp (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ProductCharts.intPrimeComplement p _) _ _)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.quasiCompact_pieceMap_comp_baseChange : QuasiCompact (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.pieceMap p s U S ≫ _root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.fromLocalizationAtPrime s p) :=
  _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelRegularity.quasiCompact_of_finite_openCover (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.pieceMap p s U S ≫ _root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.fromLocalizationAtPrime s p) (fun i : S => Spec (CommRingCat.of (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntPrimeLocalization p Γ(X, (U i.1).1))))
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.pieceInclusion p U S) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.exists_mem_range_pieceInclusion p U S) (fun i => by
      rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.pieceInclusion_pieceMap_baseChange]
      have := (U i.1).2.isOpenImmersion_fromSpec
      exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelRegularity.quasiCompact_specLocalization_comp (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ProductCharts.intPrimeComplement p _) _ _)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.isIso_stalkMap_pieceMap_comp_baseChange (y : Spec (CommRingCat.of (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.PieceRing p U S))) : IsIso ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.pieceMap p s U S ≫ _root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.fromLocalizationAtPrime s p).stalkMap y) :=
  _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelRegularity.isIso_stalkMap_of_openCover (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.pieceMap p s U S ≫ _root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.fromLocalizationAtPrime s p) (fun i : S => Spec (CommRingCat.of (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntPrimeLocalization p Γ(X, (U i.1).1))))
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.pieceInclusion p U S) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.exists_mem_range_pieceInclusion p U S) (fun i x => by
      rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.pieceInclusion_pieceMap_baseChange]
      have := (U i.1).2.isOpenImmersion_fromSpec
      exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelRegularity.isIso_stalkMap_specLocalization_comp (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ProductCharts.intPrimeComplement p _) _ _ x) y

end

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.comap_pieceMap_eq_span (π : X.IdealSheafData) (t : ∀ i, Γ(X, (U i).1)) (hgen : ∀ i, π.ideal (U i) = Ideal.span {t i}) :
    π.comap (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.pieceMap p s U S ≫ _root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.fromLocalizationAtPrime s p) = Scheme.IdealSheafData.ofIdealTop (Ideal.span
      {(Scheme.ΓSpecIso (CommRingCat.of (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.PieceRing p U S))).inv (fun i => algebraMap _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntPrimeLocalization p Γ(X, (U i.1).1)) (t i.1))}) := by
  apply _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ideal_sheaf_eq_of_locally_eq
  intro y
  obtain ⟨i, x, rfl⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.exists_mem_range_pieceInclusion p U S y
  refine ⟨_, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.pieceInclusion p U S i, inferInstance, ⟨x, rfl⟩, ?_⟩
  rw [← Scheme.IdealSheafData.comap_comp, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.pieceInclusion_pieceMap_baseChange, Scheme.IdealSheafData.comap_comp,
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.GeneratorLocus.comap_fromSpec_eq_specIdealSheaf, _root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.ProjectiveBlowup.comap_specIdealSheaf_specMap, hgen, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FlatPullback.comap_ideal_sheaf_of_top_ideal]
  unfold _root_.Desingularization.Blowup.specIdealSheaf
  congr 1
  rw [Ideal.map_span, Ideal.map_span, Ideal.map_span, Set.image_singleton, Set.image_singleton, Set.image_singleton]
  congr 2
  erw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ProductCharts.specMap_map_ΓSpecIso_inv]
  rfl

end
end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.PieceRings
