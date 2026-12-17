import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FlatFiberGenericPoints.TensorChart.KernelIntersection
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ReducedSections.ReducedOverSmooth
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.FlatBaseChangeSupplement
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JointlyDominant
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FlatFiberGenericPoints.iInf_ker_pullback_fromSpecStalk_eq_bot (X X' Z P : Scheme.{u}) (f : X' ⟶ X) [Flat f] [IsLocallyNoetherian X]
    [IsLocallyNoetherian X'] (ξ : X) (hred : IsReduced (f.fiber ξ))
    (g : Z ⟶ X) (a : P ⟶ Z) (q : P ⟶ X') (sq : IsPullback a q g f) (hg : ∀ z : Z, g z = ξ)
    (ι : Type u) (x : ι → X')
    (hcov : ∀ x' : X', f x' = ξ → (∀ y : X', f y = ξ → y ⤳ x' → y = x') → ∃ i, x i = x') :
    ⨅ i, Scheme.Hom.ker (pullback.fst q (X'.fromSpecStalk (x i))) = ⊥ := by
  choose O hpO hO using fun p0 : P =>
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FlatFiberGenericPoints.TensorChart.exists_affine_iInf_ker_ideal_le_bot X X' Z P f ξ hred g a q sq hg ι x hcov p0
  have htop : ⨆ p0, (O p0).1 = ⊤ :=
    eq_top_iff.mpr fun p0 _ => TopologicalSpace.Opens.mem_iSup.mpr ⟨p0, hpO p0⟩
  exact le_antisymm
    (Scheme.IdealSheafData.le_of_iSup_eq_top O htop fun p0 => (hO p0).trans bot_le) bot_le

end

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.jointly_dominant_over_fiber_generic_points_of_reduced_of_smooth (hSR : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ReducedOfSmooth.{u}) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JointlyDominantOverFiberGenericPoints.{u} := by
  intro X X' Z P f _ _ ξ T _ _ a q sq hT ι x _ hcov
  have : IsLocallyNoetherian X' := LocallyOfFiniteType.isLocallyNoetherian f
  have hs : Smooth (pullback.snd f (X.fromSpecResidueField ξ)) :=
    MorphismProperty.of_isPullback (P := @Smooth)
      (IsPullback.of_hasPullback f (X.fromSpecResidueField ξ)) ‹_›
  have hred : IsReduced (f.fiber ξ) :=
    @hSR _ _ (pullback.snd f (X.fromSpecResidueField ξ)) hs inferInstance
  refine _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FlatFiberGenericPoints.iInf_ker_pullback_fromSpecStalk_eq_bot X X' Z P f ξ hred (T ≫ X.fromSpecStalk ξ) a q sq (fun z => ?_) ι x hcov
  rw [Scheme.Hom.comp_apply, hT z, Scheme.fromSpecStalk_closedPoint]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.jointly_dominant_over_fiber_generic_points : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JointlyDominantOverFiberGenericPoints.{u} := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.jointly_dominant_over_fiber_generic_points_of_reduced_of_smooth _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.reduced_of_smooth_over_reduced

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JointlyDominant
