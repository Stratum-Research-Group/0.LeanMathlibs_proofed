import Desingularization.SemistableReduction.EquivariantFamilies.PulledBackFunctionSymm
import Desingularization.SemistableReduction.EquivariantFamilies.ExtendedEmbeddingParameter
import Desingularization.SemistableReduction.StableCharts.SpecializationTimesUnit
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.EquivariantActions.ExtendedEmbeddingChart
open Desingularization.SemistableReduction.LocalMonomialization Desingularization.SemistableReduction.FormalFlows Desingularization.HenselianFunctions Desingularization.SemistableReduction.FormalFlows.TowerExtensions Desingularization.SemistableReduction.FormalFlows.TowerExtensions.Specialization Desingularization.SemistableReduction.FormalFlows.TowerExtensions.Specialization.GenericBallPoints

noncomputable section
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → IsometricFamily K a}
  {ℓA : Fin nA → HenselianPointAction k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTowerData p K a FF ℓA} {Y : PushedValuation X}

open Classical in
def extendedEmbeddingOrZero (Z : LaterGaussExtension Y) (γ : Ω) : Ω := if h : γ ∈ adjoinTuple (adjoinTuple K ![Y.u]) Z.b then Z.Qb ⟨γ, h⟩ else 0

theorem extendedEmbeddingOrZero_eq (Z : LaterGaussExtension Y) (f : adjoinTuple (adjoinTuple K ![Y.u]) Z.b) : extendedEmbeddingOrZero Z f = Z.Qb f := by
  rw [extendedEmbeddingOrZero, dif_pos f.2]

theorem variables_mem_chart_localRing (Z : LaterGaussExtension Y) (hIF : ∀ i, Z.R₁.IsMultipleOfFullMonomial (parameterAndGaussVariables Z i)) (i : Fin (Z.m + 1)) : parameterAndGaussVariables Z i ∈ Z.R₁.R :=
  RationalRankCharts.ProductChartMemLocalHenselization.isMultipleOfFullMonomial_mem_localRing Z.R₁ (hIF i)

theorem extendedEmbedding_mem_of_mem_adjoin (Z : LaterGaussExtension Y) (G : Set Ω) (hG : G ⊆ adjoinTuple (adjoinTuple K ![Y.u]) Z.b) (f : adjoinTuple (adjoinTuple K ![Y.u]) Z.b)
    (hf : (f : Ω) ∈ Algebra.adjoin k G) (T : Subalgebra k Ω) (hT : ∀ γ ∈ G, extendedEmbeddingOrZero Z γ ∈ T) : Z.Qb f ∈ T := by
  have hle : Algebra.adjoin k G ≤ (T.comap Z.Qb).map (adjoinTuple (adjoinTuple K ![Y.u]) Z.b).val := by
    refine Algebra.adjoin_le fun x hx => ?_
    refine ⟨⟨x, hG hx⟩, ?_, rfl⟩
    show Z.Qb ⟨x, hG hx⟩ ∈ T
    rw [← extendedEmbeddingOrZero_eq Z ⟨x, hG hx⟩]
    exact hT x hx
  obtain ⟨f', hf', e⟩ := hle hf
  have : f' = f := Subtype.ext e
  subst this
  exact hf'

theorem mem_adjoinTuple_of_isAffineModel (Z : LaterGaussExtension Y) {A₂ : Subalgebra k Ω} (hA₂ : IsAffineModel (normValuation Ω) K A₂) :
    ∀ γ ∈ A₂, γ ∈ adjoinTuple (adjoinTuple K ![Y.u]) Z.b := fun γ hγ =>
  LocalHenselizationBoundary.base_le_adjoinTuple_gaussVariables Z ((hA₂.2.2 γ).2 ⟨γ, hγ, 1, one_mem _, by simp⟩)

theorem mem_thirdChart_of_mem_of_secondChart_eq {A₂ : Subalgebra k Ω} (hA₂R : (X.C₂.R : Set Ω) = localizationSetAtCenter (normValuation Ω) A₂) :
    ∀ γ ∈ A₂, γ ∈ X.C₃.R := fun γ hγ => by
  have h2 : γ ∈ (X.C₂.R : Set Ω) := by
    rw [hA₂R]
    exact ⟨γ, hγ, 1, one_mem _, by simp, by simp⟩
  exact (X.h₃ true).le.1.1 h2

end
end Desingularization.SemistableReduction.EquivariantActions.ExtendedEmbeddingChart
