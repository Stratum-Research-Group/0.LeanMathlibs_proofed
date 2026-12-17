import Desingularization.LogResolution.StableChartRefinement.MonomialPointNorm
open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall
open Desingularization.LogResolution.LocalMonomialization
namespace MonomialElements
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω}
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → AutomorphismFamily κg K a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA}

def toParameterData (Y : PushedValuationWithFamilies X) : PushedValuation X where
  u := Y.u
  ru := Y.ru
  s' := Y.s'
  c := Y.c
  ru_pos := Y.ru_pos
  ru_lt := Y.ru_lt
  ru_gt := Y.ru_gt
  indep := Y.indep
  gauss := Y.gauss
  Q := Y.Q
  Q_u := Y.Q_u
  Q_eq := Y.Q_eq

theorem nnnorm_gaussVariable_and_scaledParams (Y : PushedValuationWithFamilies X) : ‖Y.u‖₊ = Y.ru ∧ ∀ i, ‖Y.s' i‖₊ = 1 := by
  have h := Y.gauss.1
  refine ⟨?_, fun i => ?_⟩
  · have h0 := h (Fin.castAdd (X.e + X.e) 0)
    simp only [Fin.append_left] at h0
    exact h0
  · have h0 := h (Fin.natAdd 1 (Fin.castAdd X.e i))
    simp only [Fin.append_right, Fin.append_left, Pi.one_apply] at h0
    exact h0

theorem norm_fourthScale_mul_scaledParams_div_le_one (Y : PushedValuationWithFamilies X) (i : Fin X.e) : ‖((X.ν₄ : K) : Ω) * (Y.s' i / Y.u)‖ ≤ 1 := by
  obtain ⟨hu, hs⟩ := nnnorm_gaussVariable_and_scaledParams Y
  have key : ‖((X.ν₄ : K) : Ω)‖₊ ≤ Y.ru := by
    by_contra hc
    push Not at hc
    have h2 : X.ρ * Y.ru ≤ X.ρ * ‖((X.ν₄ : K) : Ω)‖₊ := mul_le_mul_of_nonneg_left hc.le zero_le
    exact absurd (lt_of_lt_of_le Y.ru_gt (h2.trans X.ν_le.2.2)) (lt_irrefl 1)
  rw [← coe_nnnorm, nnnorm_mul, nnnorm_div, hu, hs i, ← mul_div_assoc, mul_one]
  exact_mod_cast div_le_one_of_le₀ key zero_le

theorem norm_embedding_eq_of_isMonomial [CompleteSpace Ω] (Y : PushedValuationWithFamilies X) (b : centerSubring X.C₃) (hb : X.C₃.IsMonomial ((b : K) : Ω))
    (f : adjoinTuple K ![Y.u]) (hf : (f : Ω) = ((b : K) : Ω)) : ‖Y.Q f‖ = ‖((b : K) : Ω)‖ := by
  have hb4 : ((b : K) : Ω) ∈ X.C₄.R := X.h₄.le.1.1 b.2
  obtain ⟨y, hy, hT⟩ := X.h₄.unit b ⟨b, hb4⟩ rfl hb
  set σ : Fin X.e → Ω := fun i => ((X.ν₄ : K) : Ω) * (Y.s' i / Y.u) with hσ
  have hadm : Desingularization.HenselianFunctions.IsAdmissible (Desingularization.HenselianFunctions.maximalIdealMvPolynomial (Desingularization.restrict (normValuation Ω) K) (centerSubring X.C₄) X.e) (Desingularization.HenselianFunctions.evalPoint (restrictPoint K.val (centerSubring X.C₄)) σ) := by
    refine PointExtension.isAdmissible_evalPoint_of_norm_le_one (v := Desingularization.restrict (normValuation Ω) K) (centerSubring X.C₄) _ (fun r => ⟨?_, fun hr => ?_⟩) σ (norm_fourthScale_mul_scaledParams_div_le_one Y)
    · have h0 := nnnorm_le_one_of_mem_centerRing X.C₄ r.2
      show ‖((r : K) : Ω)‖ ≤ 1
      exact_mod_cast h0
    · exact hr
  rw [Y.Q_eq b f hf, hT _ hadm, norm_mul]
  have h1 := (IsPresentedFunction.norm_sub_lt_one_and_norm_le_one hy _ hadm).1
  rw [map_one] at h1
  have hy1 : ‖y (Desingularization.HenselianFunctions.evalPoint (restrictPoint K.val (centerSubring X.C₄)) σ)‖ = 1 := by
    have h2 := PointExtension.norm_eq_of_norm_sub_lt (x := y (Desingularization.HenselianFunctions.evalPoint (restrictPoint K.val (centerSubring X.C₄)) σ)) (y := (1 : Ω)) (by rwa [norm_one])
    rwa [norm_one] at h2
  rw [hy1, mul_one]
  simp [Desingularization.HenselianFunctions.evalPoint, restrictPoint]

end MonomialElements
end Desingularization.LogResolution.PushedBall
