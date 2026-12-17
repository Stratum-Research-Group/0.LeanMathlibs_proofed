import Desingularization.SemistableReduction.StableCharts.FiberAndUnitBallPreservation
import Desingularization.SemistableReduction.StableCharts.AlgHomNearIdentity
import Desingularization.SemistableReduction.StableCharts.PushedVariableNorms
import Desingularization.SemistableReduction.StableCharts.LogNormalizer
open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FormalFlows
open Desingularization.SemistableReduction.LocalMonomialization
namespace StableToricRefinement
namespace ConjugationFamilies
namespace SecondChartRestriction
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → IsometricFamily K a}
  {ℓA : Fin nA → HenselianPointAction k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTowerData p K a FF ℓA}

theorem norm_embedding_sub_lt_one [CompleteSpace Ω] (Y : PushedValuation X) (b : chartSubring X.C₃) (f : adjoinTuple K ![Y.u])
    (hf : (f : Ω) = ((b : K) : Ω)) : ‖Y.Q f - f‖ < 1 := by
  have hb4 : ((b : K) : Ω) ∈ X.C₄.R := X.h₄.le.1.1 b.2
  set σ : Fin X.e → Ω := fun i => ((X.ν₄ : K) : Ω) * (Y.s' i / Y.u) with hσ
  have hadm : Desingularization.HenselianFunctions.IsAdmissible (Desingularization.HenselianFunctions.maximalIdealMvPolynomial (Desingularization.restrict (normValuation Ω) K) (chartSubring X.C₄) X.e) (Desingularization.HenselianFunctions.evalPoint (restrictPoint K.val (chartSubring X.C₄)) σ) := by
    refine HenselianExtensionMap.isAdmissible_evalPoint_of_norm_le_one (v := Desingularization.restrict (normValuation Ω) K) (chartSubring X.C₄) _ (fun r => ⟨?_, fun hr => ?_⟩) σ (MonomialElements.norm_fourthNormalizer_mul_pushVariables_div_le_one Y)
    · have h0 := MonomialElements.nnnorm_le_one_of_mem_localRing X.C₄ r.2
      show ‖((r : K) : Ω)‖ ≤ 1
      exact_mod_cast h0
    · exact hr
  have h := (Desingularization.HenselianFunctions.IsHenselianFunction.norm_sub_lt_one_and_norm_le_one (X.h₄.hf b ⟨b, hb4⟩ rfl) _ hadm).1
  have e : Desingularization.HenselianFunctions.evalPoint (restrictPoint K.val (chartSubring X.C₄)) σ (MvPolynomial.C ⟨b, hb4⟩) = ((b : K) : Ω) := by
    simp [Desingularization.HenselianFunctions.evalPoint, restrictPoint]
  rw [e] at h
  rw [Y.Q_eq b f hf, hf]
  exact h

theorem mem_adjoinTuple_parameter_of_mem_secondChart (Y : PushedValuation X) {f : Ω} (hf : f ∈ X.C₂.R) : f ∈ adjoinTuple K ![Y.u] :=
  (le_sup_left : K ≤ adjoinTuple K ![Y.u]) (MonomialElements.mem_of_mem_localRing X.C₂ hf)

theorem mem_thirdChart_of_mem_secondChart {f : Ω} (hf : f ∈ X.C₂.R) : f ∈ X.C₃.R := (X.h₃ true).le.1.1 hf

noncomputable def restrictSecondChart (Y : PushedValuation X) : X.C₂.R →ₐ[k] Ω where
  toFun f := Y.Q ⟨f, mem_adjoinTuple_parameter_of_mem_secondChart Y f.2⟩
  map_one' := map_one Y.Q
  map_mul' x y := map_mul Y.Q ⟨x, mem_adjoinTuple_parameter_of_mem_secondChart Y x.2⟩ ⟨y, mem_adjoinTuple_parameter_of_mem_secondChart Y y.2⟩
  map_zero' := map_zero Y.Q
  map_add' x y := map_add Y.Q ⟨x, mem_adjoinTuple_parameter_of_mem_secondChart Y x.2⟩ ⟨y, mem_adjoinTuple_parameter_of_mem_secondChart Y y.2⟩
  commutes' c := Y.Q.commutes c

theorem restrictSecondChart_apply (Y : PushedValuation X) (f : X.C₂.R) : restrictSecondChart Y f = Y.Q ⟨f, mem_adjoinTuple_parameter_of_mem_secondChart Y f.2⟩ := rfl

theorem norm_restrictSecondChart_sub_lt_one [CompleteSpace Ω] (Y : PushedValuation X) (f : X.C₂.R) : ‖restrictSecondChart Y f - f‖ < 1 :=
  norm_embedding_sub_lt_one Y ⟨⟨f, MonomialElements.mem_of_mem_localRing X.C₂ f.2⟩, mem_thirdChart_of_mem_secondChart f.2⟩ ⟨f, mem_adjoinTuple_parameter_of_mem_secondChart Y f.2⟩ rfl

theorem norm_restrictSecondChart_monomialCoordinates [CompleteSpace Ω] (Y : PushedValuation X) (i : Fin X.C₂.r) (f : X.C₂.R) (hf : (f : Ω) = X.C₂.x i) :
    ‖restrictSecondChart Y f‖ = ‖X.C₂.x i‖ := by
  have hm : X.C₃.IsMonomial (X.C₂.x i) := MonomialElements.isMonomial_of_isDominatedBy (X.h₃ true).le (MonomialElements.isMonomial_monomialCoordinates X.C₂ i)
  rw [← hf] at hm ⊢
  exact MonomialElements.norm_embedding_eq_of_isMonomial Y ⟨⟨f, MonomialElements.mem_of_mem_localRing X.C₂ f.2⟩, mem_thirdChart_of_mem_secondChart f.2⟩ hm ⟨f, mem_adjoinTuple_parameter_of_mem_secondChart Y f.2⟩ rfl

end SecondChartRestriction
end ConjugationFamilies
end StableToricRefinement
end Desingularization.SemistableReduction.FormalFlows
