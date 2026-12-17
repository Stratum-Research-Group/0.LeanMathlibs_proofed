import Desingularization.FunctorialResolution.SmoothBaseChangeOfTower.FiberGenericKernels
import Desingularization.FunctorialResolution.FlatPullbackGenericPoints.LocalKernels
import Desingularization.FunctorialResolution.ReducednessUnderSmoothMaps.ReducednessOfSmoothAlgebras
import Desingularization.LogResolution.FunctionFieldModels.CotangentRankSupplement
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.StatementDefinitionsSupplement
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology

universe u

namespace Desingularization.FunctorialResolution.SmoothBaseChangeOfTower

def GenericFiberKernelsTrivialOfFlat : Prop :=
  ∀ (X X' Z P : Scheme.{u}) (f : X' ⟶ X) [Flat f] [IsLocallyNoetherian X] [IsLocallyNoetherian X'] (ξ : X),
    IsReduced (f.fiber ξ) →
    ∀ (g : Z ⟶ X) (a : P ⟶ Z) (q : P ⟶ X'), IsPullback a q g f → (∀ z : Z, g z = ξ) →
    ∀ (ι : Type u) (x : ι → X'),
      (∀ x' : X', f x' = ξ → (∀ y : X', f y = ξ → y ⤳ x' → y = x') → ∃ i, x i = x') →
      ⨅ i, Scheme.Hom.ker (pullback.fst q (X'.fromSpecStalk (x i))) = ⊥

end Desingularization.FunctorialResolution.SmoothBaseChangeOfTower

namespace Desingularization.FunctorialResolution

theorem generic_fiber_kernels_trivial_of_flat : SmoothBaseChangeOfTower.GenericFiberKernelsTrivialOfFlat.{u} := by
  intro X X' Z P f _ _ _ ξ hred g a q sq hg ι x hcov
  choose O hO hle using
    FlatPullbackGenericPoints.iInf_ker_le_bot_locally X X' Z P f ξ hred g a q sq hg ι x hcov
  refine le_bot_iff.mp (Scheme.IdealSheafData.le_of_iSup_eq_top O ?_ fun p ↦ hle p)
  exact top_le_iff.mp fun p _ ↦ TopologicalSpace.Opens.mem_iSup.mpr ⟨p, hO p⟩

theorem generic_fiber_kernels_trivial_of_smooth : SmoothBaseChangeOfTower.FiberGenericKernelsTrivial.{u} := by
  intro X X' Z P f _ _ ξ T _ _ a q sq hT ι x _ hcov
  have : IsLocallyNoetherian X' := LocallyOfFiniteType.isLocallyNoetherian f
  have : Smooth (f.fiberToSpecResidueField ξ) :=
    smooth_isStableUnderBaseChange.of_isPullback
      (IsPullback.of_hasPullback f (X.fromSpecResidueField ξ)) ‹Smooth f›
  have hred : IsReduced (f.fiber ξ) :=
    ReducednessUnderSmoothMaps.reduced_of_smooth_over_reduced _ _ (f.fiberToSpecResidueField ξ)
  exact generic_fiber_kernels_trivial_of_flat X X' Z P f ξ hred (T ≫ X.fromSpecStalk ξ) a q sq
    (fun z ↦ by simp [hT z, Scheme.fromSpecStalk_closedPoint]) ι x hcov

end Desingularization.FunctorialResolution
