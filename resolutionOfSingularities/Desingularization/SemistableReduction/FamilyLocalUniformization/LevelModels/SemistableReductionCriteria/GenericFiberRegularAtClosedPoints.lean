import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.SemistableReductionCriteria.GenericFiberRegularEverywhere
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.BaseChangeComponents.LogCoordinateCorrespondence
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.BaseChangeComponents.SmoothSchemeRegular
open AlgebraicGeometry CategoryTheory
universe u
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings

theorem smooth_pullback_snd_of_comp {X S T T' : Scheme.{u}} (f : X ⟶ S) (a : T ⟶ S) (b : T' ⟶ T) (c : T' ⟶ S) (hc : c = b ≫ a)
    (h : Smooth (Limits.pullback.snd f a)) : Smooth (Limits.pullback.snd f c) := by
  subst hc
  rw [← Limits.pullbackLeftPullbackSndIso_inv_snd_snd f a b]
  infer_instance

theorem genericFiberRegularEverywhere_of_regularAtClosed (h0 : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.BaseChangeSplitsIntoRegularFunctionFieldModels.{u}) : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ExistsRegularComponentModels.{u} := by
  intro k _ O _ _ _ _ g ι hg X₀ f _ _ _ _ hsm
  obtain ⟨h, K, iF, iA, G, iG, Mg, γ, hF, hiso, hs, -⟩ := h0 k O g ι hg X₀ f hsm
  refine ⟨h, K, iF, iA, G, iG, Mg, γ, hF, hiso, hs, fun i x => ?_⟩
  have hinj : Function.Injective (ι : O →+* g.Eb) := hg.1
  let φ : FractionRing O →+* g.Eb := IsFractionRing.lift hinj
  have hφ : (ι : O →+* g.Eb) = φ.comp (algebraMap O (FractionRing O)) := by
    ext a; exact (IsFractionRing.lift_algebraMap hinj a).symm
  have hc : Spec.map (CommRingCat.ofHom (ι : O →+* g.Eb)) =
      Spec.map (CommRingCat.ofHom φ) ≫ Spec.map (CommRingCat.ofHom (algebraMap O (FractionRing O))) := by
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, ← hφ]
  have h1 : Smooth (Limits.pullback.snd f (Spec.map (CommRingCat.ofHom (ι : O →+* g.Eb)))) :=
    Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.smooth_pullback_snd_of_comp f _ _ _ hc hsm
  have h2 : γ i = Limits.Sigma.ι G i ≫ Limits.Sigma.desc γ := (Limits.Sigma.ι_desc γ i).symm
  have h3 : IsOpenImmersion (γ i) := by rw [h2]; infer_instance
  have h4 : Smooth ((Mg i).s) := by rw [hs i]; infer_instance
  exact Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.SmoothRegularity.isRegularLocalRing_stalk_of_smooth (Mg i).s x

end Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
