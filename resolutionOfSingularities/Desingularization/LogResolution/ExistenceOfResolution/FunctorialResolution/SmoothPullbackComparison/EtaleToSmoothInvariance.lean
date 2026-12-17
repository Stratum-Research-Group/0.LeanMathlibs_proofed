import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterAtGenericPoints.CanonicalCenterRestriction
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterAtGenericPoints.FlatKernelComparison
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MaximalGeneralizations
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAlongSmoothMaps
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SmoothBaseChangeOfCenter.GenericSingularPoints
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SmoothPullbackComparison.AgreementCondition
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SmoothPullbackComparison.TowerComparison
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.FunctorialResolutionOverInt
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.FunctorialResolutionOverIntSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SmoothPullbackComparison.EtaleToSmoothInvariance
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SmoothPullbackComparison.smoothInvariant_of_etaleInvariant_of_smoothPullbacksAgree (hC : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SmoothPullbackComparison.SmoothPullbacksAgree.{u}) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalInvariantOfEtaleInvariant.{u} := by
  intro p _ j R V ξ J hξ hp hJ hEt Y y hy a b ha hb
  have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SmoothBaseChangeOfCenter.isNoetherian_intVariety V
  set K := Scheme.Hom.ker (J.subschemeι ≫ pullback.fst ((R.T V).p j) (V.X.fromSpecStalk ξ)) with hKdef
  have hK : K.comap (pullback.fst ((R.T V).p j) (V.X.fromSpecStalk ξ)) = J := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterAtGenericPoints.ker_comp_pullbackFst_comap_eq_self _ ξ J
  have key : ∀ (W : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVariety.{u}) (c : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVarietySmoothHom W V) (w : W.X) (hc : c.f w = ξ),
      J.comap (R.localSchemeMapOfEq c w ξ hc) =
        (K.comap (R.map c j)).comap (pullback.fst ((R.T W).p j) (W.X.fromSpecStalk w)) := by
    intro W c w hc
    rw [← hK]
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SmoothPullbackComparison.comap_localizationMap_eq R c w ξ hc K
  rw [key Y a y ha, key Y b y hb]
  have hGa := (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SmoothBaseChangeOfCenter.isGenericSingular_iff_of_smooth R _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.regular_iff_along_smooth _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.flat_maximal_generalization_iff a y).1 hy
  have hGb := (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SmoothBaseChangeOfCenter.isGenericSingular_iff_of_smooth R _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.regular_iff_along_smooth _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.flat_maximal_generalization_iff b y).1 hy
  refine hC p V Y _ _ ((R.T V).p j) ((R.T Y).p j) a.f b.f (R.map a j) (R.map b j)
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SmoothBaseChangeOfCenter.isProper_tower_projection R V) a.smooth b.smooth (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SmoothBaseChangeOfCenter.isPullback_tower_map R a) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SmoothBaseChangeOfCenter.isPullback_tower_map R b) K ξ hp ?_ y ha hb
    (fun z hz hzy => hGa.2 z (hz.trans ha.symm) hzy) (fun z hz hzy => hGb.2 z (hz.trans hb.symm) hzy) ?_
  · have : QuasiCompact (J.subschemeι ≫ pullback.fst ((R.T V).p j) (V.X.fromSpecStalk ξ)) :=
      _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterAtGenericPoints.quasiCompact_subschemeι_comp_pullbackFst ((R.T V).p j) ξ J
    have hs : (K.support : Set ((R.T V).Y j)) =
        closure (Set.range (J.subschemeι ≫ pullback.fst ((R.T V).p j) (V.X.fromSpecStalk ξ))) :=
      Scheme.Hom.support_ker _
    rw [hs]
    refine closure_minimal ?_ (isClosed_closure.preimage ((R.T V).p j).continuous)
    rintro _ ⟨z, rfl⟩
    have hz : J.subschemeι z ∈ (J.support : Set _) := by
      rw [← Scheme.IdealSheafData.range_subschemeι]; exact ⟨z, rfl⟩
    have h1 : pullback.snd ((R.T V).p j) (V.X.fromSpecStalk ξ) (J.subschemeι z) =
        IsLocalRing.closedPoint (V.X.presheaf.stalk ξ) := hJ hz
    refine Set.mem_preimage.mpr (subset_closure (Set.mem_singleton_iff.mpr ?_))
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SmoothPullbackComparison.apply_pullbackFst_of_closedPoint ((R.T V).p j) ξ (J.subschemeι z) h1
  · intro Y' ι hea heb y' hay hby hmax
    let a' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVarietySmoothHom Y' V := ⟨ι ≫ a.f, by have := hea; infer_instance⟩
    let b' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVarietySmoothHom Y' V := ⟨ι ≫ b.f, by have := heb; infer_instance⟩
    have hay' : a'.f y' = ξ := (Scheme.Hom.comp_apply _ _ _).trans hay
    have hby' : b'.f y' = ξ := (Scheme.Hom.comp_apply _ _ _).trans hby
    have hgen : R.IsGenericSingular Y' y' := (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SmoothBaseChangeOfCenter.isGenericSingular_iff_of_smooth R _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.regular_iff_along_smooth _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.flat_maximal_generalization_iff a' y').2
      ⟨by rw [hay']; exact hξ, fun z hz hzy => hmax z (by
        have := hz.trans hay'
        rwa [Scheme.Hom.comp_apply] at this) hzy⟩
    have h0 := hEt Y' y' hgen a' b' hea heb hay' hby'
    rw [key Y' a' y' hay', key Y' b' y' hby'] at h0
    have hκ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SmoothPullbackComparison.towerComparison R a a' ι rfl = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SmoothPullbackComparison.towerComparison R b b' ι rfl := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SmoothPullbackComparison.towerComparison_eq R a b a' b' ι rfl rfl
    let s := Y'.X.fromSpecStalk y'
    let f0 := pullback.fst ((R.T Y).p j) (s ≫ ι)
    let g0 := pullback.snd ((R.T Y).p j) (s ≫ ι)
    have w0 : (f0 ≫ R.map a j) ≫ (R.T V).p j = (g0 ≫ s) ≫ a'.f := by
      rw [Category.assoc, (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SmoothBaseChangeOfCenter.isPullback_tower_map R a).w, ← Category.assoc, pullback.condition]
      simp only [a', Category.assoc]
      rfl
    let u := (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SmoothBaseChangeOfCenter.isPullback_tower_map R a').lift (f0 ≫ R.map a j) (g0 ≫ s) w0
    have hu : u ≫ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SmoothPullbackComparison.towerComparison R a a' ι rfl = f0 := by
      apply (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SmoothBaseChangeOfCenter.isPullback_tower_map R a).hom_ext
      · rw [Category.assoc, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SmoothPullbackComparison.towerComparison_comp_map, IsPullback.lift_fst]
      · rw [Category.assoc, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SmoothPullbackComparison.towerComparison_comp_projection, ← Category.assoc, IsPullback.lift_snd, Category.assoc, ← pullback.condition]
    let ψ : pullback ((R.T Y).p j) (s ≫ ι) ⟶ pullback ((R.T Y').p j) s :=
      pullback.lift u g0 (IsPullback.lift_snd _ _ _ _)
    have hψ : ψ ≫ pullback.fst _ _ ≫ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SmoothPullbackComparison.towerComparison R a a' ι rfl = f0 := by
      rw [← Category.assoc, pullback.lift_fst, hu]
    have ea : (K.comap (R.map a j)).comap f0 =
        ((K.comap (R.map a' j)).comap (pullback.fst ((R.T Y').p j) s)).comap ψ := by
      rw [← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp,
        ← Scheme.IdealSheafData.comap_comp, ← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SmoothPullbackComparison.towerComparison_comp_map R a a' ι rfl]
      congr 1
      rw [← hψ]
      simp only [Category.assoc]
    have eb : (K.comap (R.map b j)).comap f0 =
        ((K.comap (R.map b' j)).comap (pullback.fst ((R.T Y').p j) s)).comap ψ := by
      rw [← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp,
        ← Scheme.IdealSheafData.comap_comp, ← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SmoothPullbackComparison.towerComparison_comp_map R b b' ι rfl]
      congr 1
      rw [← hψ, hκ]
      simp only [Category.assoc]
    rw [ea, eb, h0]

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SmoothPullbackComparison.EtaleToSmoothInvariance
