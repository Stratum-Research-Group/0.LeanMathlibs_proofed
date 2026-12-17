import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.PrimeMonomialIdealHeight
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ToricKrullDim
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart

theorem eq_of_add_one_eq_add_one (a b : WithBot ℕ∞) (h : a + 1 = b + 1) : a = b := by
  induction a using WithBot.recBotCoe with
  | bot =>
    induction b using WithBot.recBotCoe with
    | bot => rfl
    | coe b => exact absurd h.symm (by simp)
  | coe a =>
    induction b using WithBot.recBotCoe with
    | bot => simp at h
    | coe b =>
      have h' : a + 1 = b + 1 := by exact_mod_cast h
      congr 1
      induction a using ENat.recTopCoe with
      | top =>
        induction b using ENat.recTopCoe with
        | top => rfl
        | coe b => exact absurd h'.symm (by simp)
      | coe a =>
        induction b using ENat.recTopCoe with
        | top => simp at h'
        | coe b =>
          have h2 : a + 1 = b + 1 := by exact_mod_cast h'
          have h3 : a = b := by omega
          rw [h3]

theorem finrank_span_eq_of_isToric {r : ℕ} (Q : AddSubmonoid (Fin r → ℤ)) (hQ : IsToric Q) :
    Module.finrank ℤ (Submodule.span ℤ (Q : Set (Fin r → ℤ))) = r := by
  have hs : Submodule.span ℤ (Q : Set (Fin r → ℤ)) = ⊤ := by
    rw [← Submodule.toAddSubgroup_inj, Submodule.span_int_eq_addSubgroupClosure, hQ.2.2]
    rfl
  rw [hs, finrank_top, Module.finrank_fin_fun]

theorem finrank_span_le {r : ℕ} (s : Set (Fin r → ℤ)) :
    Module.finrank ℤ (Submodule.span ℤ s) ≤ r := by
  have hle := Submodule.finrank_le (R := ℤ) (Submodule.span ℤ s)
  rwa [Module.finrank_fin_fun] at hle

end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ToricKrullDim
