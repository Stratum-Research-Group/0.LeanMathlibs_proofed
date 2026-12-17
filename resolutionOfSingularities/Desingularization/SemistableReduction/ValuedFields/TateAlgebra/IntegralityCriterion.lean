import Desingularization.SemistableReduction.ValuedFields.TateAlgebra.OrbitProductPower
import Desingularization.SemistableReduction.ValuedFields.TateAlgebra.RestrictedProjection
open Polynomial Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.ClosedSubfields

universe u
namespace Desingularization.SemistableReduction.RegularModels.AffineSemistableModels

theorem integrality_criterion {p : ℕ} [Fact p.Prime] (hU : HullDynamics.universalExtension.{u}) (hR : ExistsRetraction.{u}) :
    RootsOfUnityIntegral.{u} p := by
  intro H _ _ _ _ P K' Kc Pc m w y hmaxi hK'P hsph hcard1 hcard2 hG hKc hy hPc hf1 i
  have hyi : IsIntegral Kc y := hy.isIntegral
  have hle := completedBase_le_closedSubfield hK'P hKc hPc
  choose fc hfc1 hfc2 hfc3 using fun i => polynomial_of_mem_tateAlgebra (hf1 i)
  have hfc : ∀ i, IsRestricted (fc i) ∧ (∀ I, ‖MvPowerSeries.coeff I (fc i)‖ ≤ 1) ∧
      (((minpoly Pc y).coeff i : Pc) : H) = evalAt w (MvPowerSeries.map P.subtype (fc i)) :=
    fun i => ⟨hfc1 i, hfc2 i, (hfc3 i).symm⟩
  have hT := orbitProd_coeff_mem_tate (p := p) hU hmaxi hK'P hsph hcard1 hcard2 hG hKc hPc hle y hyi fc hfc i
  have e : (((muPolynomial hle y).coeff i : Pc) : H) = (((minpoly Kc y).coeff i : Kc) : H) := by
    unfold muPolynomial; rw [coeff_map]; rfl
  rw [e] at hT
  exact memTateAlgebra_of_existsRetraction hR P K' Kc m w hK'P hsph hG hKc _ ((minpoly Kc y).coeff i).2 hT

end Desingularization.SemistableReduction.RegularModels.AffineSemistableModels
