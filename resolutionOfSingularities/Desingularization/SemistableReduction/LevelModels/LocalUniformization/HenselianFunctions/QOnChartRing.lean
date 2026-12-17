import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.FamilyPointsOverEtaOne
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.ProductChartRingHomExtension
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.EmbeddingNorms
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.LogScale
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.ValuationCharts.ImmediateExtensions
noncomputable section
open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization
namespace BallNormStability
namespace FamilyConjugation
namespace SecondChartPoint
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → ParameterFamily K a}
  {ℓA : Fin nA → EntireLetter k (restrictValuation (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA}

theorem norm_embedding_sub_lt_one [CompleteSpace Ω] (Y : PushedValuationData X) (b : chartSubring X.C₃) (f : adjoinParams K ![Y.u])
    (hf : (f : Ω) = ((b : K) : Ω)) : ‖Y.Q f - f‖ < 1 := by
  have hb4 : ((b : K) : Ω) ∈ X.C₄.R := X.h₄.le.1.1 b.2
  set σ : Fin X.e → Ω := fun i => ((X.ν₄ : K) : Ω) * (Y.s' i / Y.u) with hσ
  have hadm : IsAdmissiblePoint (extendedMaximalIdeal (restrictValuation (normValuation Ω) K) (chartSubring X.C₄) X.e) (evalPoint (restrictPoint K.val (chartSubring X.C₄)) σ) := by
    refine ExtensionTransfer.isAdmissiblePoint_evalPoint_of_norm_le_one (v := restrictValuation (normValuation Ω) K) (chartSubring X.C₄) _ (fun r => ⟨?_, fun hr => ?_⟩) σ (MonomialElements.norm_fourthScale_mul_letterVar_div_le_one Y)
    · have h0 := MonomialElements.nnnorm_le_one_of_mem_chart_ring X.C₄ r.2
      show ‖((r : K) : Ω)‖ ≤ 1
      exact_mod_cast h0
    · exact hr
  have h := (IsHenselianFunction.norm_sub_lt_one_and_norm_le_one (X.h₄.hf b ⟨b, hb4⟩ rfl) _ hadm).1
  have e : evalPoint (restrictPoint K.val (chartSubring X.C₄)) σ (MvPolynomial.C ⟨b, hb4⟩) = ((b : K) : Ω) := by
    simp [evalPoint, restrictPoint]
  rw [e] at h
  rw [Y.Q_eq b f hf, hf]
  exact h

theorem mem_adjoinParams_distinguishedVar_of_mem_secondChart (Y : PushedValuationData X) {f : Ω} (hf : f ∈ X.C₂.R) : f ∈ adjoinParams K ![Y.u] :=
  (le_sup_left : K ≤ adjoinParams K ![Y.u]) (MonomialElements.mem_of_mem_chart_ring X.C₂ hf)

theorem mem_thirdChart_ring_of_mem_secondChart_ring {f : Ω} (hf : f ∈ X.C₂.R) : f ∈ X.C₃.R := (X.h₃ true).le.1.1 hf

noncomputable def qOnChartRing (Y : PushedValuationData X) : X.C₂.R →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)] Ω where
  toFun f := Y.Q ⟨f, mem_adjoinParams_distinguishedVar_of_mem_secondChart Y f.2⟩
  map_one' := map_one Y.Q
  map_mul' x y := map_mul Y.Q ⟨x, mem_adjoinParams_distinguishedVar_of_mem_secondChart Y x.2⟩ ⟨y, mem_adjoinParams_distinguishedVar_of_mem_secondChart Y y.2⟩
  map_zero' := map_zero Y.Q
  map_add' x y := map_add Y.Q ⟨x, mem_adjoinParams_distinguishedVar_of_mem_secondChart Y x.2⟩ ⟨y, mem_adjoinParams_distinguishedVar_of_mem_secondChart Y y.2⟩
  commutes' c := Y.Q.commutes c

theorem qOnChartRing_apply (Y : PushedValuationData X) (f : X.C₂.R) : qOnChartRing Y f = Y.Q ⟨f, mem_adjoinParams_distinguishedVar_of_mem_secondChart Y f.2⟩ := rfl

theorem norm_qOnChartRing_sub_lt_one [CompleteSpace Ω] (Y : PushedValuationData X) (f : X.C₂.R) : ‖qOnChartRing Y f - f‖ < 1 :=
  norm_embedding_sub_lt_one Y ⟨⟨f, MonomialElements.mem_of_mem_chart_ring X.C₂ f.2⟩, mem_thirdChart_ring_of_mem_secondChart_ring f.2⟩ ⟨f, mem_adjoinParams_distinguishedVar_of_mem_secondChart Y f.2⟩ rfl

theorem norm_qOnChartRing_boundaryCoord [CompleteSpace Ω] (Y : PushedValuationData X) (i : Fin X.C₂.r) (f : X.C₂.R) (hf : (f : Ω) = X.C₂.x i) :
    ‖qOnChartRing Y f‖ = ‖X.C₂.x i‖ := by
  have hm : X.C₃.IsMonomial (X.C₂.x i) := MonomialElements.isMonomial_of_isRefinedBy (X.h₃ true).le (MonomialElements.isMonomial_boundaryCoord X.C₂ i)
  rw [← hf] at hm ⊢
  exact MonomialElements.norm_embedding_eq_of_isMonomial Y ⟨⟨f, MonomialElements.mem_of_mem_chart_ring X.C₂ f.2⟩, mem_thirdChart_ring_of_mem_secondChart_ring f.2⟩ hm ⟨f, mem_adjoinParams_distinguishedVar_of_mem_secondChart Y f.2⟩ rfl

end SecondChartPoint
end FamilyConjugation
end BallNormStability
end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
