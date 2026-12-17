import Desingularization.SemistableReduction.ResidueCharP.NormalizedBlowups.SeparatedModels.SeparatedModel
open AlgebraicGeometry CategoryTheory
namespace Desingularization.SemistableReduction.BlowupModels
open Desingularization.SemistableReduction.SchemeModels Desingularization.RegularLocalRings Desingularization.SemistableReduction.LevelIdeals Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization
universe u
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Field K] [Algebra k K] {S : Scheme.{u}} [IsIntegral S]

noncomputable def ofSeparatedOver (M : ValuedFunctionFieldModel S vk K) {O' : Type u} [CommRing O'] (κ : O' ≃+* vk.integer) (pz : S ⟶ Spec (CommRingCat.of O')) [IsSeparated pz]
    (hfn : ∀ y : O', M.baseFunction pz y = algebraMap k K (κ y : k)) : SeparatedModel S vk K :=
  { M with
    sep := by
      rw [show Limits.terminal.from S = pz ≫ Limits.terminal.from _ from Limits.terminal.hom_ext _ _]
      infer_instance
    kinG := fun c => ⟨pz.appTop.hom ((Scheme.ΓSpecIso (CommRingCat.of O')).inv.hom (κ.symm c)), by
      have h := hfn (κ.symm c)
      rw [κ.apply_symm_apply] at h
      exact h⟩ }

end Desingularization.SemistableReduction.BlowupModels
