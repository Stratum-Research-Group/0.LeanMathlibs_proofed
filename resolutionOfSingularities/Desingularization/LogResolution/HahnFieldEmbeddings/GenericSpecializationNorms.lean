import Desingularization.LogResolution.HahnFieldEmbeddings.SpecializationNorm
open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.LogResolution.AdditiveWords
open Desingularization.LogResolution.PushedBall Desingularization.HenselianFunctions Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.PushedBall.ChartDynamics Desingularization.LogResolution.PushedBall.ChartDynamics.Specialization Desingularization.LogResolution.AdditiveWords.ScaledPointMaps

variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω}
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → AutomorphismFamily κg K a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA} {Y : PushedValuationWithFamilies X}

theorem genericSpecialisationPreservesNorms : GenericSpecialisationPreservesNorms (X := X) (Y := Y) := by
  intro Z j hj hBig hC hA hAk H
  classical
  choose y z hy hz hyz using exists_eq_div_isGivenByPresentedFunction Z
  let g : extensionField Z × Bool → extensionField Z := fun q => if q.2 then z q.1 else y q.1
  obtain ⟨c, hc⟩ := exists_specialisation_norm_eq_of_isGivenByPresentedFunction hBig Z j hj (H ×ˢ (Finset.univ : Finset Bool)) g (by
    rintro ⟨h, bb⟩ -
    cases bb
    · exact hy h
    · exact hz h)
  refine ⟨c, fun ϑ hϑ h hh => ?_⟩
  have e1 := hc (h, false) (Finset.mem_product.2 ⟨hh, Finset.mem_univ _⟩) ϑ hϑ
  have e2 := hc (h, true) (Finset.mem_product.2 ⟨hh, Finset.mem_univ _⟩) ϑ hϑ
  simp only [g, Bool.false_eq_true, if_false, if_true] at e1 e2
  rw [hyz h, map_div₀, map_div₀, norm_div, norm_div, e1, e2]

end Desingularization.LogResolution.AdditiveWords
