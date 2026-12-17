import Desingularization.LogResolution.HahnFieldEmbeddings.PulledPointFunctionInverse
import Desingularization.LogResolution.HahnFieldEmbeddings.ExtendedPointGaussVariable
import Desingularization.LogResolution.StableChartRefinement.SpecializationTimesUnit
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.AdditiveWords.ThirdChartMembership
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.PushedBall Desingularization.HenselianFunctions Desingularization.LogResolution.PushedBall.ChartDynamics Desingularization.LogResolution.PushedBall.ChartDynamics.Specialization Desingularization.LogResolution.PushedBall.ChartDynamics.Specialization.BallPoints

noncomputable section
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω} [Desingularization.LogResolution.IsPerfectPrimeField k]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → AutomorphismFamily κg K a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA} {Y : PushedValuationWithFamilies X}

open Classical in
def extendedPointFun (Z : GaussExtension Y) (γ : Ω) : Ω := if h : γ ∈ adjoinTuple (adjoinTuple K ![Y.u]) Z.b then Z.Qb ⟨γ, h⟩ else 0

theorem extendedPointFun_eq_extendedPoint (Z : GaussExtension Y) (f : adjoinTuple (adjoinTuple K ![Y.u]) Z.b) : extendedPointFun Z f = Z.Qb f := by
  rw [extendedPointFun, dif_pos f.2]

theorem variables_mem_centerRing (Z : GaussExtension Y) (hIF : ∀ i, Z.R₁.IsMultipleOfFullMonomial (allGaussVars Z i)) (i : Fin (Z.m + 1)) : allGaussVars Z i ∈ Z.R₁.R :=
  PushedChart.PushedChartHenselizationContains.isMultipleOfFullMonomial_mem_centerRing Z.R₁ (hIF i)

theorem extendedPoint_mem_of_mem_adjoin (Z : GaussExtension Y) (G : Set Ω) (hG : G ⊆ adjoinTuple (adjoinTuple K ![Y.u]) Z.b) (f : adjoinTuple (adjoinTuple K ![Y.u]) Z.b)
    (hf : (f : Ω) ∈ Algebra.adjoin k G) (T : Subalgebra k Ω) (hT : ∀ γ ∈ G, extendedPointFun Z γ ∈ T) : Z.Qb f ∈ T := by
  have hle : Algebra.adjoin k G ≤ (T.comap Z.Qb).map (adjoinTuple (adjoinTuple K ![Y.u]) Z.b).val := by
    refine Algebra.adjoin_le fun x hx => ?_
    refine ⟨⟨x, hG hx⟩, ?_, rfl⟩
    show Z.Qb ⟨x, hG hx⟩ ∈ T
    rw [← extendedPointFun_eq_extendedPoint Z ⟨x, hG hx⟩]
    exact hT x hx
  obtain ⟨f', hf', e⟩ := hle hf
  have : f' = f := Subtype.ext e
  subst this
  exact hf'

theorem mem_adjoinTuple_of_isAffineModel (Z : GaussExtension Y) {A₂ : Subalgebra k Ω} (hA₂ : IsAffineModel κg (normValuation Ω) K A₂) :
    ∀ γ ∈ A₂, γ ∈ adjoinTuple (adjoinTuple K ![Y.u]) Z.b := fun γ hγ =>
  LocalHenselizationCharts.le_adjoinTuple_gaussVars Z ((hA₂.2.2 γ).2 ⟨γ, hγ, 1, one_mem _, by simp⟩)

theorem mem_thirdChart_of_mem_of_centerRing_eq {A₂ : Subalgebra k Ω} (hA₂R : (X.C₂.R : Set Ω) = centerLocalization (normValuation Ω) A₂) :
    ∀ γ ∈ A₂, γ ∈ X.C₃.R := fun γ hγ => by
  have h2 : γ ∈ (X.C₂.R : Set Ω) := by
    rw [hA₂R]
    exact ⟨γ, hγ, 1, one_mem _, by simp, by simp⟩
  exact (X.h₃ true).le.1.1 h2

end
end Desingularization.LogResolution.AdditiveWords.ThirdChartMembership
