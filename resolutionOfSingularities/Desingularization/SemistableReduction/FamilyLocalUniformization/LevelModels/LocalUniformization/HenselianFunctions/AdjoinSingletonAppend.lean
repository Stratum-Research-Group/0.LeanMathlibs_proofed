import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.LocalUniformization.HenselianFunctions.TorusActionStability
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Charts.CenterSubalgebra
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.TranscendentalAppend
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.ValuationCharts.ImmediateExtensions
noncomputable section
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.StabilizingGaussExtensionCorankSucc
variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem _root_.Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.StabilizingGaussExtensionCorankSucc.range_vec_single_eq (u₀ : Ω) : Set.range ![u₀] = {u₀} := by ext; simp [eq_comm]

theorem _root_.Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.StabilizingGaussExtensionCorankSucc.isGaussTuple_append_of_isGaussTuple_sup {K₀ : IntermediateField k Ω} {j : ℕ} {T : Fin j → Ω} {N : ℕ} {a : Fin N → Ω}
    {M : IntermediateField k Ω} (hMa : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K₀ T) a ≤ M) {u₀ : Ω} {r₀ : ℝ≥0}
    (hGu : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsGaussTuple (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) M.val ![u₀] ![r₀]) {s : ℕ} {u : Fin s → Ω} {c : Fin s → ℝ≥0}
    (hG : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsGaussTuple (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) ((M ⊔ k⟮u₀⟯) ⊔ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K₀ (Fin.append T ![u₀])) a).val u c) :
    Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsGaussTuple (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) (M ⊔ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K₀ T) a).val (Fin.append ![u₀] u) (Fin.append ![r₀] c) := by
  rw [sup_eq_left.2 hMa]
  refine Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies.isGaussTuple_append hGu (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.MonomialElements.isGaussTuple_of_le ?_ hG)
  refine sup_le (le_sup_left.trans le_sup_left) ?_
  rw [Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.StabilizingGaussExtensionCorankSucc.range_vec_single_eq]
  exact le_sup_right.trans le_sup_left

theorem _root_.Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.StabilizingGaussExtensionCorankSucc.sup_adjoin_singleton_sup_adjoin_eq_append (A : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) Ω) (u₀ : Ω) {s : ℕ} (u : Fin s → Ω) :
    (A ⊔ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) {u₀}) ⊔ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) (Set.range u) =
      A ⊔ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) (Set.range (Fin.append ![u₀] u)) := by
  rw [Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.StabilizingGaussExtensionCorankSucc.range_append, Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.StabilizingGaussExtensionCorankSucc.range_vec_single_eq, Algebra.adjoin_union, sup_assoc]

theorem _root_.Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.StabilizingGaussExtensionCorankSucc.adjoinParams_sup_adjoin_singleton_eq_append (K₀ : IntermediateField k Ω) {j : ℕ} (T : Fin j → Ω) (u₀ : Ω) :
    Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K₀ T ⊔ IntermediateField.adjoin k ((({u₀} : Finset Ω)) : Set Ω) = Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K₀ (Fin.append T ![u₀]) := by
  rw [← Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.StabilizingGaussExtensionCorankSucc.adjoinParams_adjoinParams, Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.StabilizingGaussExtensionCorankSucc.adjoinParams_singleton]
  simp

theorem _root_.Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.StabilizingGaussExtensionCorankSucc.hasMonomialDenominatorsOver_axisRing_of_append (hCtr : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.StabilizingGaussExtensionCorankSucc.CenterSubalgebraSupAdjoinEq (k := k) (Ω := Ω)) (hB : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsLargeExtension k Ω) {K₀ : IntermediateField k Ω} {j : ℕ}
    {T : Fin j → Ω} {u₀ : Ω} {r₀ : ℝ≥0} (hr1 : r₀ < 1) (hu : ‖u₀‖₊ = r₀)
    {F : IntermediateField k Ω} (C : Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.ValuationChart (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) F) {s : ℕ} (u : Fin s → Ω)
    (Ax : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.FormalFlow (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K₀ T)) (Ax' : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.FormalFlow (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K₀ (Fin.append T ![u₀])))
    (hSg : (Ax'.Sg : Set Ω) = Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.localizationAtCenterSubalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) (Ax.Sg ⊔ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) (Set.range ![u₀])))
    (hD : ∀ B : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) Ω, Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.IsAffineModel (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K₀ (Fin.append T ![u₀])) B → (Ax'.Sg : Set Ω) = Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.localizationAtCenter (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) B →
      C.HasMonomialDenominatorsOver (B ⊔ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) (Set.range u))) :
    ∀ B : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) Ω, Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.IsAffineModel (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K₀ T) B → (Ax.Sg : Set Ω) = Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.localizationAtCenter (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) B →
      C.HasMonomialDenominatorsOver (B ⊔ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) (Set.range (Fin.append ![u₀] u))) := by
  intro B hBa hBs
  have hA := Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.IsAffineModel.sup_adjoin hBa {u₀} (by
    intro z hz
    rw [Finset.mem_singleton] at hz
    subst hz
    have : ‖z‖₊ ≤ 1 := hu ▸ hr1.le
    simpa [Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation] using this)
  rw [Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.StabilizingGaussExtensionCorankSucc.adjoinParams_sup_adjoin_singleton_eq_append] at hA
  rw [← Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.StabilizingGaussExtensionCorankSucc.sup_adjoin_singleton_sup_adjoin_eq_append]
  refine hD _ (by simpa using hA) ?_
  rw [hSg, hCtr _ _ hBs, Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.StabilizingGaussExtensionCorankSucc.range_vec_single_eq]

end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.StabilizingGaussExtensionCorankSucc
end Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases
