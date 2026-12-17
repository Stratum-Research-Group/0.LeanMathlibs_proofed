import Desingularization.SemistableReduction.LevelModels.BaseChangeComponents.FunctionFieldModel
import Desingularization.SemistableReduction.LevelModels.BaseChangeComponents.IrreducibleComponentDecomposition
import Desingularization.SemistableReduction.LevelModels.SemistableReductionCriteria.GenericFiberRegularAtClosedPoints
import Desingularization.SemistableReduction.ResidueCharP.SemistableBlowups.GenericFiberExtension
open AlgebraicGeometry CategoryTheory
universe u
namespace Desingularization.SemistableReduction.LevelIdeals
open Desingularization.SemistableReduction.SemistableCharts.GenericPoint

theorem genericFiberIsDisjointUnionOfRegularModels : GenericFiberIsDisjointUnionOfRegularModels.{u} := by
  intro kk _ O _ _ _ g ι hg X₀ f _ _ _ _ hsm
  have hinj : Function.Injective ι := hg.1
  let φ : FractionRing O →+* g.Eb := IsFractionRing.lift hinj
  have hφ : ι = φ.comp (algebraMap O (FractionRing O)) := by
    ext a
    exact (IsFractionRing.lift_algebraMap hinj a).symm
  have hc : Spec.map (CommRingCat.ofHom ι) =
      Spec.map (CommRingCat.ofHom φ) ≫
        Spec.map (CommRingCat.ofHom (algebraMap O (FractionRing O))) := by
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, ← hφ]
  have h1 : Smooth (Limits.pullback.snd f (Spec.map (CommRingCat.ofHom ι))) :=
    Desingularization.SemistableReduction.LevelSubrings.smooth_pullback_snd_of_comp f _ _ _ hc hsm
  have hLN : IsLocallyNoetherian (Limits.pullback f (Spec.map (CommRingCat.ofHom ι))) :=
    LocallyOfFiniteType.isLocallyNoetherian
      (Limits.pullback.snd f (Spec.map (CommRingCat.ofHom ι)))
  have hCS : CompactSpace
      ↥(Limits.pullback f (Spec.map (CommRingCat.ofHom ι)) : Scheme.{u}) :=
    QuasiCompact.compactSpace_of_compactSpace
      (Limits.pullback.snd f (Spec.map (CommRingCat.ofHom ι)))
  have hN : IsNoetherian (Limits.pullback f (Spec.map (CommRingCat.ofHom ι))) := {}
  have hdom : ∀ y : (Limits.pullback f (Spec.map (CommRingCat.ofHom ι)) : Scheme.{u}),
      IsDomain ((Limits.pullback f (Spec.map (CommRingCat.ofHom ι))).presheaf.stalk y) :=
    fun y => by
      have := Desingularization.SemistableReduction.SemistableCharts.SmoothRegularity.isRegularLocalRing_stalk_of_smooth
        (Limits.pullback.snd f (Spec.map (CommRingCat.ofHom ι))) y
      exact Desingularization.RegularLocalRings.Normality.IsRegularLocalRing.isDomain _
  obtain ⟨h, U, hint, hiso⟩ :=
    exists_isIso_sigmaDesc_integral_opens (Limits.pullback f (Spec.map (CommRingCat.ofHom ι)))
  have hM := fun i => @exists_functionFieldModel g.Eb _ (U i) (hint i)
    ((U i).ι ≫ Limits.pullback.snd f (Spec.map (CommRingCat.ofHom ι)))
    inferInstance inferInstance inferInstance
  choose K iF iA Mg hs t ht using hM
  refine ⟨h, K, iF, iA, fun i => (U i : Scheme.{u}), hint, Mg, fun i => (U i).ι,
    fun i => ⟨t i, ht i⟩, hiso, hs, fun i x => ?_⟩
  have h4 : Smooth ((Mg i).s) := by
    rw [hs i]
    infer_instance
  exact Desingularization.SemistableReduction.SemistableCharts.SmoothRegularity.isRegularLocalRing_stalk_of_smooth (Mg i).s x

end Desingularization.SemistableReduction.LevelIdeals
