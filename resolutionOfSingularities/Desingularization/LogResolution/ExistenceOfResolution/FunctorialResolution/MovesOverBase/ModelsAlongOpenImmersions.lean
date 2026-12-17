import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.BirationalModel
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.BlowupModelDomination
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.FunctionFieldModel
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.StalkRegularity
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.StalkToSubalgebra
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.ModelsAlongOpenImmersions
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace

universe u

section

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K] {S S' : Scheme.{u}} [IsIntegral S] [IsIntegral S']
  (M : _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.FunctionFieldModel S k K) (f : S' ⟶ S) (U : S.Opens) (hU : Dense (U : Set S)) [IsIso (f ∣_ U)] [LocallyOfFiniteType f]
  [QuasiCompact f] [IsSeparated f]

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.functionFieldEquivOfOpen : S.functionField ≃+* S'.functionField := (asIso (_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NormalizedBlowupModels.DominatingMorphisms.functionFieldMap f U hU)).commRingCatIsoToRingEquiv

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.functionFieldEquivOfOpen_apply (a : S.functionField) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.functionFieldEquivOfOpen f U hU a = (_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NormalizedBlowupModels.DominatingMorphisms.functionFieldMap f U hU).hom a := rfl

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.modelAlongOpenImmersion : _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.FunctionFieldModel S' k K where
  s := f ≫ M.s
  ft := by have := M.ft; infer_instance
  qc := by have := M.qc; infer_instance
  sep := by have := M.sep; infer_instance
  φ := M.φ.comp (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.functionFieldEquivOfOpen f U hU).symm.toRingHom
  bij := M.bij.comp (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.functionFieldEquivOfOpen f U hU).symm.bijective
  kcomp := by
    intro c
    rw [← M.kcomp c]
    show M.φ ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.functionFieldEquivOfOpen f U hU).symm _) = _
    congr 1
    rw [RingEquiv.symm_apply_eq, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.functionFieldEquivOfOpen_apply, _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NormalizedBlowupModels.DominatingMorphisms.functionFieldMap_germ f U hU ⊤ trivial]
    rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.modelAlongOpenImmersion_structureMap : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.modelAlongOpenImmersion M f U hU).s = f ≫ M.s := rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.modelAlongOpenImmersion_φ (a : S'.functionField) : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.modelAlongOpenImmersion M f U hU).φ a = M.φ ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.functionFieldEquivOfOpen f U hU).symm a) := rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.compatible_modelAlongOpenImmersion : _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IsFunctionFieldCompatible M (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.modelAlongOpenImmersion M f U hU) f := by
  intro x' a
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.modelAlongOpenImmersion_φ]
  congr 1
  rw [RingEquiv.symm_apply_eq, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.functionFieldEquivOfOpen_apply]
  exact (_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NormalizedBlowupModels.DominatingMorphisms.functionFieldMap_stalkToFunctionField f U hU x' a).symm

end

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K] {S S' : Scheme.{u}} [IsIntegral S] [IsIntegral S']
  (M : _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.FunctionFieldModel S k K) (f : S' ⟶ S) (U0 : S.Opens) (hU0 : Dense (U0 : Set S)) [IsIso (f ∣_ U0)] [LocallyOfFiniteType f]
  [QuasiCompact f] [IsSeparated f]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.modelAlongOpenImmersion_dominates (x' : S') : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.Dominates ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.modelAlongOpenImmersion M f U0 hU0).point x') (M.point (f.base x')) := by
  let β : S.presheaf.stalk (f.base x') →+* (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.modelAlongOpenImmersion M f U0 hU0).point x' :=
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NormalizedBlowupModels.StalkImages.stalkEquivPoint (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.modelAlongOpenImmersion M f U0 hU0) x').toRingHom.comp (f.stalkMap x').hom
  have : IsLocalHom β := ⟨fun a ha => by
    have h2 : IsUnit ((f.stalkMap x').hom a) := by
      have := ha.map (_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NormalizedBlowupModels.StalkImages.stalkEquivPoint (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.modelAlongOpenImmersion M f U0 hU0) x').symm.toRingHom
      simpa [β] using this
    exact IsLocalHom.map_nonunit _ h2⟩
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NormalizedBlowupModels.DominatingMorphisms.dominates_point_of_isLocalHom M β (fun a => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.compatible_modelAlongOpenImmersion M f U0 hU0 x' a)

end

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.ModelsAlongOpenImmersions
