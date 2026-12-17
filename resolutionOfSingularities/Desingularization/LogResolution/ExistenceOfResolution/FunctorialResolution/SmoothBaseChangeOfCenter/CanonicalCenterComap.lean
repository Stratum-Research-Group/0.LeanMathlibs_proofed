import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalCenterChoice
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SmoothBaseChangeOfCenter.GenericSingularPoints
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SmoothBaseChangeOfCenter.JointlyDominantKernels
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SmoothBaseChangeOfCenter.PullbackSquareKernels
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.FlatBaseChangeSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.FunctorialResolutionOverInt
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.FunctorialResolutionOverIntSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SmoothBaseChangeOfCenter.CanonicalCenterComap
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology

universe u

section

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SmoothBaseChangeOfCenter.localSchemeMapOfEq_eq_pullbackSquareLocalMapOfEq {j : ℕ} (R : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerRule.{u} j) {V W : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVariety.{u}} (a : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVarietySmoothHom W V)
    (w : W.X) (ξ : V.X) (h : a.f w = ξ) : R.localSchemeMapOfEq a w ξ h = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SmoothBaseChangeOfCenter.pullbackSquareLocalMapOfEq (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SmoothBaseChangeOfCenter.isPullback_tower_map R a) w ξ h := by
  subst h
  rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SmoothBaseChangeOfCenter.canonical_center_comap_of_smooth_of_local_kernel_le (hL : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SmoothBaseChangeOfCenter.LocalKernelInfLe.{u}) (hK : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.KerFlatBaseChangeOfQcqs.{u}) (hI : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealSheafComapInfOfFlat.{u})
    (hG : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GenericPointsPreimageIffOfFlat.{u}) (hRS : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityInvariantUnderSmooth.{u}) (hRO : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVarietyRegularLocusOpen.{u}) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterOfLocalChoiceSmoothPullback.{u} := by
  intro j R J hC hOK V W a
  have := a.smooth
  have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SmoothBaseChangeOfCenter.smooth_tower_map R a
  have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SmoothBaseChangeOfCenter.isNoetherian_intVariety V
  have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SmoothBaseChangeOfCenter.isProper_tower_projection R V
  have hfin : Finite {ξ : V.X // R.IsGenericSingular V ξ} := (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SmoothBaseChangeOfCenter.finite_genericSingular R hRO V).to_subtype
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.centerOfLocalChoice
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SmoothBaseChangeOfCenter.comap_iInf_of_finite hI]
  rw [iInf_congr fun ξ : {ξ : V.X // R.IsGenericSingular V ξ} =>
    @hK _ _ _ ((J V ξ.1 ξ.2).subschemeι ≫ pullback.fst ((R.T V).p j) (V.X.fromSpecStalk ξ.1))
      (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SmoothBaseChangeOfCenter.quasiCompact_subschemeι_comp_pullbackFst ((R.T V).p j) ξ.1 (J V ξ.1 ξ.2)) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SmoothBaseChangeOfCenter.quasiSeparated_subschemeι_comp_pullbackFst ((R.T V).p j) ξ.1 (J V ξ.1 ξ.2))
      (R.map a j) _]
  apply le_antisymm
  · refine le_iInf fun ξ => ?_
    refine le_trans ?_ (hL V.X W.X ((R.T V).Y j) ((R.T W).Y j) a.f ((R.T V).p j) ((R.T W).p j) (R.map a j)
      (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SmoothBaseChangeOfCenter.isPullback_tower_map R a) ξ.1 (J V ξ.1 ξ.2) (hOK V ξ.1 ξ.2).1 {w : {w : W.X // R.IsGenericSingular W w} // a.f w.1 = ξ.1}
      (fun i => i.1.1) (fun i => i.2) ?_)
    · refine le_iInf fun i => (iInf_le _ i.1).trans (le_of_eq ?_)
      rw [← hC V W a i.1.1 ξ.1 i.2 i.1.2 ξ.2, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SmoothBaseChangeOfCenter.localSchemeMapOfEq_eq_pullbackSquareLocalMapOfEq]
      rfl
    · intro x' hx' hmax
      have hg : R.IsGenericSingular W x' := (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SmoothBaseChangeOfCenter.isGenericSingular_iff_of_smooth R hRS hG a x').2
        ⟨by rw [hx']; exact ξ.2, fun y hy hs => hmax y (hy.trans hx') hs⟩
      exact ⟨⟨⟨x', hg⟩, hx'⟩, rfl⟩
  · refine le_iInf fun w => ?_
    have hξ : R.IsGenericSingular V (a.f w.1) := ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SmoothBaseChangeOfCenter.isGenericSingular_iff_of_smooth R hRS hG a w.1).1 w.2).1
    refine (iInf_le _ (⟨a.f w.1, hξ⟩ : {ξ : V.X // R.IsGenericSingular V ξ})).trans ?_
    rw [← hC V W a w.1 (a.f w.1) rfl w.2 hξ, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SmoothBaseChangeOfCenter.localSchemeMapOfEq_eq_pullbackSquareLocalMapOfEq]
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SmoothBaseChangeOfCenter.ker_pullbackSnd_le_ker_comap (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SmoothBaseChangeOfCenter.isPullback_tower_map R a) w.1 _ rfl (J V _ hξ)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.canonical_center_comap_of_smooth (hA : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JointlyDominantOverFiberGenericPoints.{u}) (hK : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.KerFlatBaseChangeOfQcqs.{u}) (hI : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealSheafComapInfOfFlat.{u}) (hG : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GenericPointsPreimageIffOfFlat.{u})
    (hRS : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityInvariantUnderSmooth.{u}) (hRO : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVarietyRegularLocusOpen.{u}) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterOfLocalChoiceSmoothPullback.{u} :=
  _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SmoothBaseChangeOfCenter.canonical_center_comap_of_smooth_of_local_kernel_le (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SmoothBaseChangeOfCenter.localKernelInfLe_of_jointlyDominant hA) hK hI hG hRS hRO

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SmoothBaseChangeOfCenter.CanonicalCenterComap
