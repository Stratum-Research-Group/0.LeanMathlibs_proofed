import Desingularization.FunctorialResolution.SmoothBaseChangeOfTower.FiberGenericKernels
import Desingularization.LogResolution.FunctionFieldModels.CotangentRankSupplement
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.StatementDefinitionsSupplement
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Desingularization.SingleBlowup.BlowupResolutions Desingularization.Functorial Topology

universe u

namespace Desingularization.FunctorialResolution

lemma SmoothBaseChangeOfTower.localMapAt_eq_ofPullback {k : Type u} [Field k] {j : ℕ} (R : FunctorialBlowupTower k j) {V W : Desingularization.Functorial.Variety k} (a : SmoothMorphism W V)
    (w : W.scheme) (ξ : V.scheme) (h : a.f w = ξ) : R.localSchemeMapOfEq a w ξ h = SmoothBaseChangeOfTower.localMapAtOfPullback (SmoothBaseChangeOfTower.map_isPullback R a) w ξ h := by
  subst h
  rw [FunctorialBlowupTower.localSchemeMapOfEq.eq_1, SmoothBaseChangeOfTower.localMapAtOfPullback.eq_1,
    FunctorialBlowupTower.localSchemeMap.eq_1, SmoothBaseChangeOfTower.localMapOfPullback.eq_1]

theorem smooth_base_change_of_local_kernel_le (hL : SmoothBaseChangeOfTower.LocalKernelLe.{u}) : Desingularization.FunctorialResolution.Ingredients.GlobalCenterSmoothCompatible.{u} := by
  intro k _ _ p _ _ j R J hcan hadm V W a
  haveI : Smooth a.f := a.smooth
  haveI : Smooth (R.map a j) := SmoothBaseChangeOfTower.map_smooth R a
  haveI : IsLocallyNoetherian V.scheme := by
    haveI := V.5
    exact LocallyOfFiniteType.isLocallyNoetherian V.structureMap
  haveI : IsProper ((R.T V).toBase j) := SmoothBaseChangeOfTower.tower_proper R V
  have sq := SmoothBaseChangeOfTower.map_isPullback R a
  
  have hK : ∀ (ξ : V.scheme) (hξ : R.IsGenericSingularPoint V ξ),
      (Scheme.Hom.ker ((J V ξ hξ).subschemeι ≫
          pullback.fst ((R.T V).toBase j) (V.scheme.fromSpecStalk ξ))).comap (R.map a j) =
        Scheme.Hom.ker (pullback.snd ((J V ξ hξ).subschemeι ≫
          pullback.fst ((R.T V).toBase j) (V.scheme.fromSpecStalk ξ)) (R.map a j)) := by
    intro ξ hξ
    exact @ker_comap_of_flat _ _ _ _
      (SmoothBaseChangeOfTower.quasiCompact_localized_closedImmersion ((R.T V).toBase j) ξ (J V ξ hξ))
      _ _
  
  have hJ : ∀ (w : W.scheme) (hw : R.IsGenericSingularPoint W w) (ξ : V.scheme)
      (hξ : R.IsGenericSingularPoint V ξ) (e : a.f w = ξ),
      (J V ξ hξ).comap (SmoothBaseChangeOfTower.localMapAtOfPullback sq w ξ e) = J W w hw := by
    intro w hw ξ hξ e
    rw [← SmoothBaseChangeOfTower.localMapAt_eq_ofPullback]
    exact hcan V W a w ξ e hw hξ
  haveI : Finite {ξ // R.IsGenericSingularPoint V ξ} :=
    (SmoothBaseChangeOfTower.finite_genericSingular R V).to_subtype
  rw [globalCenter.eq_1, globalCenter.eq_1, SmoothBaseChangeOfTower.comap_iInf_of_finite]
  apply le_antisymm
  · refine le_iInf fun ξ => ?_
    rw [hK]
    refine le_trans ?_ (hL V.scheme W.scheme ((R.T V).stage j) ((R.T W).stage j) a.f
      ((R.T V).toBase j) ((R.T W).toBase j) (R.map a j) sq ξ.1 (J V ξ.1 ξ.2) (hadm V ξ.1 ξ.2).1
      {w : W.scheme // R.IsGenericSingularPoint W w ∧ a.f w = ξ.1} (fun i => i.1) (fun i => i.2.2)
      (fun x' hx' hmin => ⟨⟨x', ?_, hx'⟩, rfl⟩))
    · refine le_iInf fun i => iInf_le_of_le ⟨i.1, i.2.1⟩ ?_
      exact (congrArg (fun I : (R.localScheme W i.1).IdealSheafData =>
        Scheme.Hom.ker (I.subschemeι ≫ pullback.fst ((R.T W).toBase j) (W.scheme.fromSpecStalk i.1)))
        (hJ i.1 i.2.1 ξ.1 ξ.2 i.2.2)).ge
    · rw [SmoothBaseChangeOfTower.isGenericSingular_iff R a, hx']
      exact ⟨ξ.2, hmin⟩
  · refine le_iInf fun w => ?_
    have hξ : R.IsGenericSingularPoint V (a.f w.1) :=
      ((SmoothBaseChangeOfTower.isGenericSingular_iff R a w.1).1 w.2).1
    refine iInf_le_of_le ⟨a.f w.1, hξ⟩ ?_
    rw [hK]
    refine le_trans (SmoothBaseChangeOfTower.ker_snd_le sq w.1 (a.f w.1) rfl (J V (a.f w.1) hξ)) ?_
    exact (congrArg (fun I : (R.localScheme W w.1).IdealSheafData =>
      Scheme.Hom.ker (I.subschemeι ≫ pullback.fst ((R.T W).toBase j) (W.scheme.fromSpecStalk w.1)))
      (hJ w.1 w.2 (a.f w.1) hξ rfl)).le

theorem smooth_base_change_of_fiber_generic_kernels_trivial (hA : SmoothBaseChangeOfTower.FiberGenericKernelsTrivial.{u}) : Desingularization.FunctorialResolution.Ingredients.GlobalCenterSmoothCompatible.{u} := by
  exact smooth_base_change_of_local_kernel_le
    (SmoothBaseChangeOfTower.local_kernel_le_of_fiber_generic_kernels_trivial hA)

end Desingularization.FunctorialResolution
