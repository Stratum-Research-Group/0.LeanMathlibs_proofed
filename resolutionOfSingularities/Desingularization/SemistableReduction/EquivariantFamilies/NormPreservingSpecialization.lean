import Desingularization.SemistableReduction.EquivariantFamilies.HenselianFunctionQuotient
import Desingularization.HenselianFunctions.HenselianFunctionAxioms
open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.EquivariantActions
open Desingularization.SemistableReduction.FormalFlows Desingularization.HenselianFunctions Desingularization.SemistableReduction.LocalMonomialization Desingularization.SemistableReduction.FormalFlows.TowerExtensions Desingularization.SemistableReduction.FormalFlows.TowerExtensions.Specialization Desingularization.SemistableReduction.EquivariantActions.HenselianExtensionFunction

variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → IsometricFamily K a}
  {ℓA : Fin nA → HenselianPointAction k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTowerData p K a FF ℓA} {Y : PushedValuation X}

theorem existsSpecializationPreservingNorms : ExistsSpecializationPreservingNorms (X := X) (Y := Y) := by
  intro Z j hj hBig hC hA hAk H
  classical
  have hB := Desingularization.HenselianFunctions.henselian_function_axioms.{u}
  choose y z hy hz hyz using exists_eq_div_isGivenByHenselianFunction hB Z
  let g : parameterGaussField Z × Bool → parameterGaussField Z := fun q => if q.2 then z q.1 else y q.1
  obtain ⟨c, hc⟩ := exists_polynomial_norm_specializationMap_eq hB hBig Z j hj (H ×ˢ (Finset.univ : Finset Bool)) g (by
    rintro ⟨h, bb⟩ -
    cases bb
    · exact hy h
    · exact hz h)
  refine ⟨c, fun ϑ hϑ h hh => ?_⟩
  have e1 := hc (h, false) (Finset.mem_product.2 ⟨hh, Finset.mem_univ _⟩) ϑ hϑ
  have e2 := hc (h, true) (Finset.mem_product.2 ⟨hh, Finset.mem_univ _⟩) ϑ hϑ
  simp only [g, Bool.false_eq_true, if_false, if_true] at e1 e2
  rw [hyz h, map_div₀, map_div₀, norm_div, norm_div, e1, e2]

end Desingularization.SemistableReduction.EquivariantActions
