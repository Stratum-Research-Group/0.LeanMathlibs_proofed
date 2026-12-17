import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.HahnFieldEmbeddings.LocalHenselizationClosure
import Desingularization.LogResolution.StableChartRefinement.ProductChartHenselization
import Desingularization.LogResolution.StableChartRefinement.ProductChartExistence
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.AdditiveWords
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.PushedBall Desingularization.HenselianFunctions Desingularization.LogResolution.PushedBall.ChartDynamics Desingularization.LogResolution.PushedBall.ChartDynamics.Specialization Desingularization.LogResolution.PushedBall.ChartDynamics.Specialization.BallPoints
namespace LocalHenselizationCharts
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω}
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → AutomorphismFamily κg K a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA} {Y : PushedValuationWithFamilies X}

theorem apply_mem_closure_of_isSpecialisationAt [CompleteSpace Ω] [IsAlgClosed Ω] [Desingularization.LogResolution.IsPerfectPrimeField k] (hL : HenselianFunctionValuesMemHenselization k Ω) (hB : IsLargeHahnField k Ω)
    (Z : GaussExtension Y) (j : Fin Z.m) (hj : Z.r j = Y.ru) (c : Fin X.e → Polynomial k)
    (ϑ : adjoinTuple (adjoinTuple K ![Y.u]) Z.b →ₐ[k] Ω) (hTh : IsSpecialisationAt Z j c ϑ)
    (x : adjoinTuple (adjoinTuple K ![Y.u]) Z.b) : ϑ x ∈ closure ((adjoinTuple (adjoinTuple K ![Y.u]) Z.b : IntermediateField k Ω) : Set Ω) := by
  obtain ⟨B₂, hB₂, hR₂⟩ := X.secondChart_isCenterOfFiniteType
  obtain ⟨C₂', A₂', hC2⟩ := productChartExists (X := X) Z hB inferInstance inferInstance inferInstance B₂ hB₂ hR₂
  have hLh := mapsIntoHenselizationOfProductChart_of_henselianFunctionValues hL Z j hj hB inferInstance inferInstance inferInstance B₂ C₂' A₂' hB₂ hR₂ hC2 c ϑ hTh
  have hA := (isAffineModel_adjoinVars hB Z).1
  obtain ⟨g, hg, h, hh, hx⟩ := (hA.2.2 x).1 x.2
  have hgF : g ∈ adjoinTuple (adjoinTuple K ![Y.u]) Z.b := (hA.2.2 g).2 ⟨g, hg, 1, one_mem _, by simp⟩
  have hhF : h ∈ adjoinTuple (adjoinTuple K ![Y.u]) Z.b := (hA.2.2 h).2 ⟨h, hh, 1, one_mem _, by simp⟩
  have e : x = ⟨g, hgF⟩ / ⟨h, hhF⟩ := Subtype.ext (by rw [hx]; rfl)
  rw [e, map_div₀]
  exact (adjoinTuple (adjoinTuple K ![Y.u]) Z.b).toSubfield.topologicalClosure.div_mem (mem_closure_of_mem_localHenselization C₂' (hLh _ hg))
    (mem_closure_of_mem_localHenselization C₂' (hLh _ hh))

theorem mem_centerRing_firstChart_of_mem_subalgebra [CompleteSpace Ω] [IsAlgClosed Ω] [Desingularization.LogResolution.IsPerfectPrimeField k] (hL : HenselianFunctionValuesMemHenselization k Ω) (hB : IsLargeHahnField k Ω)
    (Z : GaussExtension Y) (j : Fin Z.m) (hj : Z.r j = Y.ru) (c : Fin X.e → Polynomial k)
    (ϑ : adjoinTuple (adjoinTuple K ![Y.u]) Z.b →ₐ[k] Ω) (hTh : IsSpecialisationAt Z j c ϑ)
    (C' : ValuationChart (normValuation Ω) ϑ.fieldRange) (S : Subalgebra k Ω) (hS : (S : Set Ω) = localHenselization (PushedBall.movedGround κg ϑ) (normValuation Ω) C'.R)
    (hGa : IsGaussTuple (normValuation Ω) (adjoinTuple (adjoinTuple K ![Y.u]) Z.b).val (Fin.append a Y.c) 1)
    (f : centerSubalgebraSupAdjoin X.C₁ a) (hfS : (f : Ω) ∈ S) : (f : Ω) ∈ X.C₁.R := by
  have hfS' : (f : Ω) ∈ (S : Set Ω) := hfS
  rw [hS] at hfS'
  refine mem_centerRing_of_mem_closure X.C₁ (le_adjoinTuple_gaussVars Z) (MonomialElements.isGaussTuple_of_append_left hGa) f
    (closure_minimal ?_ isClosed_closure (mem_closure_of_mem_localHenselization C' hfS'))
  rintro _ ⟨x, rfl⟩
  exact apply_mem_closure_of_isSpecialisationAt hL hB Z j hj c ϑ hTh x

end LocalHenselizationCharts
end Desingularization.LogResolution.AdditiveWords
