import Mathlib
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.TorificGoodChart
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.TorificMonoidFiniteAndSplit

theorem _root_.Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.BallFamilies.TorificMonoidFiniteAndSplit.exists_addEquiv_fin_arrow_int {Λ₀ : Type} [AddCommGroup Λ₀] [Module.Free ℤ Λ₀] [Module.Finite ℤ Λ₀]
    (T : AddSubgroup Λ₀) : ∃ n : ℕ, Nonempty (T ≃+ (Fin n → ℤ)) := by
  obtain ⟨n, b⟩ :=
    Submodule.basisOfPid (Module.Free.chooseBasis ℤ Λ₀) (AddSubgroup.toIntSubmodule T)
  let e0 : T ≃+ AddSubgroup.toIntSubmodule T :=
    { toFun := fun x => ⟨x.1, x.2⟩
      invFun := fun x => ⟨x.1, x.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl }
  exact ⟨n, ⟨e0.trans b.equivFun.toAddEquiv⟩⟩

end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.TorificMonoidFiniteAndSplit
