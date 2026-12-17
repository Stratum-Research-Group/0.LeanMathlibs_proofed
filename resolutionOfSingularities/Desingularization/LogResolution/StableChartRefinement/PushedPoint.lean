import Desingularization.LogResolution.StableChartRefinement.NearExtensionPolydisc
import Desingularization.LogResolution.StableChartRefinement.ThetaPushDefs
import Desingularization.LogResolution.ValuationCharts.Monomials
import Desingularization.LogResolution.StableChartRefinement.BaseFieldImage
import Desingularization.HenselianFunctions.HenselianFunction
import Desingularization.HenselianFunctions.HenselSystemConditions
import Desingularization.LogResolution.StableChartRefinement.PresentedFunctionIdentityPrinciple
import Desingularization.LogResolution.StableChartRefinement.PushedBallLemmaSetup
import Desingularization.HenselianFunctions.HenselianFunctionRingOps
import Desingularization.LogResolution.StableChartRefinement.PresentedFunctionComp
import Desingularization.LogResolution.FFiniteResolution.HenselFunctions.ImplicitPresentation
import Desingularization.LogResolution.FFiniteResolution.HenselFunctions.TaylorTwist
import Desingularization.LogResolution.FFiniteResolution.HenselFunctions.CompletionExtension
import Desingularization.LogResolution.FFiniteResolution.HenselFunctions.PresentationExtension
import Desingularization.LogResolution.FFiniteResolution.HenselFunctions.ImplicitFunctionClosure
import Desingularization.LogResolution.FFiniteResolution.HenselFunctions.SharpPresentation
import Desingularization.LogResolution.ThickLocalUniformization.SharpClosureValueDefs
import Desingularization.LogResolution.ThickLocalUniformization.PowerSeriesTailBound
import Desingularization.LogResolution.FFiniteResolution.HenselFunctions.PowerSeriesSystem
import Desingularization.LogResolution.FFiniteResolution.HenselFunctions.Overconvergence
open IntermediateField MvPolynomial Set
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall.PushedFamilies.ThetaPush
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.AdditiveWords.GaussTupleAppend Desingularization.LogResolution.AdditiveWords.GaussTupleEvaluation

section
variable {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] {k : Type u} [Field k] [Algebra k Ω]
variable {κg : Subfield Ω}
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → AutomorphismFamily κg K a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA}

theorem pushedPoint_apply (Y : PushedValuation X) (f : K) : pushedPoint Y f = Y.Q (IntermediateField.inclusion le_sup_left f) := rfl

theorem norm_pushedPoint_eq_one (Y : PushedValuation X) (hF : PushedHasSmallerCorank Y) (f : K) (hf : (f : Ω) ∈ X.C₃.R) (h1 : ‖(f : Ω)‖ = 1) :
    ‖pushedPoint Y f‖ = 1 := by
  have h := (hF.1 (IntermediateField.inclusion le_sup_left f) hf).2.2
  rw [← h1]
  exact norm_eq_of_norm_sub_lt (by rw [h1]; exact h)

theorem norm_pushedPoint_of_isMonomial (Y : PushedValuation X) (hF : PushedHasSmallerCorank Y) (C : ValuationChart (normValuation Ω) K) (hC : C.R ≤ X.C₃.R)
    (hx : ∀ i, ‖pushedPoint Y ⟨C.x i, C.mem_of_mem_centerRing (C.x_mem i).1⟩‖ = ‖C.x i‖) (ψ : K) (hψ : C.IsMonomial (ψ : Ω)) :
    ‖pushedPoint Y ψ‖ = ‖(ψ : Ω)‖ := by
  obtain ⟨e, he, he1, a, hψa⟩ := hψ
  have heK : e ∈ K := C.mem_of_mem_centerRing he
  have e' : ψ = ⟨e, heK⟩ * ∏ i, (⟨C.x i, C.mem_of_mem_centerRing (C.x_mem i).1⟩ : K) ^ a i := by
    apply Subtype.ext
    rw [hψa, IntermediateField.coe_mul, IntermediateField.coe_prod]
    congr 1
  have he1' : ‖e‖ = 1 := by
    rw [normValuation_apply] at he1
    simpa using congrArg NNReal.toReal he1
  rw [e', map_mul, map_prod, norm_mul, norm_prod]
  simp only [map_zpow₀, norm_zpow, hx]
  rw [norm_pushedPoint_eq_one Y hF ⟨e, heK⟩ (hC he) he1', ← e', hψa, norm_mul, he1', norm_prod]
  simp [norm_zpow]

theorem secondChart_centerRing_le_thirdChart (X : ChartTower p K a FF ℓA) : X.C₂.R ≤ X.C₃.R := (X.h₃ true).le.1.1

theorem norm_pushedPoint_secondScale (Y : PushedValuation X) (hF : PushedHasSmallerCorank Y) : ‖pushedPoint Y X.ν₂‖ = ‖((X.ν₂ : K) : Ω)‖ := by
  have hx3 : ∀ i, ‖pushedPoint Y ⟨X.C₃.x i, X.C₃.mem_of_mem_centerRing (X.C₃.x_mem i).1⟩‖ = ‖X.C₃.x i‖ := fun i =>
    hF.2.1 i _ rfl
  have hx2 : ∀ i, ‖pushedPoint Y ⟨X.C₂.x i, X.C₂.mem_of_mem_centerRing (X.C₂.x_mem i).1⟩‖ = ‖X.C₂.x i‖ := fun i =>
    norm_pushedPoint_of_isMonomial Y hF X.C₃ le_rfl hx3 _ ((X.h₃ true).le.2 i)
  exact norm_pushedPoint_of_isMonomial Y hF X.C₂ (secondChart_centerRing_le_thirdChart X) hx2 (X.ν₂ : K) (X.h₂ true).mono

theorem norm_secondScale_lt_gaussRadius (Y : PushedValuation X) : ‖((X.ν₂ : K) : Ω)‖ < Y.ru := by
  have hν : ‖((X.ν₂ : K) : Ω)‖₊ < Y.ru := by
    have h1 := X.ν_le.1
    have h2 := Y.ru_gt
    by_contra hcon
    push Not at hcon
    have h3 : X.ρ * Y.ru ≤ X.ρ * ‖((X.ν₂ : K) : Ω)‖₊ := mul_le_mul_of_nonneg_left hcon X.ρ.2
    exact absurd (lt_of_lt_of_le h2 (h3.trans h1)) (lt_irrefl _)
  exact_mod_cast hν

theorem isAdmissible_evalPoint_restrictPoint (Y : PushedValuation X) (hF : PushedHasSmallerCorank Y) (P : K →ₐ[k] Ω) (hP : ∀ f, ‖P f‖ = ‖pushedPoint Y f‖)
    (x : Fin X.e → Ω) (hx : ∀ i, ‖x i‖ ≤ 1) :
    Desingularization.HenselianFunctions.IsAdmissible (Desingularization.HenselianFunctions.maximalIdealMvPolynomial (Desingularization.restrict (normValuation Ω) K) (centerSubring X.C₂) X.e)
      (Desingularization.HenselianFunctions.evalPoint (restrictPoint P (centerSubring X.C₂)) fun i => restrictPoint P (centerSubring X.C₂) X.ν₂ * (x i / Y.u)) := by
  set π := restrictPoint P (centerSubring X.C₂)
  have hπv : ∀ r : centerSubring X.C₂, π r = P (r : K) := fun _ => rfl
  have hR : ∀ r : centerSubring X.C₂, ‖π r‖ ≤ 1 ∧ (‖((r : K) : Ω)‖ < 1 → ‖π r‖ < 1) := by
    intro r
    rw [hπv, hP]
    have h := hF.1 (IntermediateField.inclusion le_sup_left (r : K)) (secondChart_centerRing_le_thirdChart X r.2)
    exact ⟨h.1, h.2.1⟩
  have hru : (0 : ℝ) < Y.ru := by exact_mod_cast Y.ru_pos
  have hu : ‖Y.u‖ = Y.ru := by
    have h := Y.gauss.1 (Fin.castAdd _ 0)
    rw [Fin.append_left, Fin.append_left, normValuation_apply] at h
    simpa using congrArg NNReal.toReal h
  have hσ : ∀ i, ‖π X.ν₂ * (x i / Y.u)‖ ≤ 1 := by
    intro i
    rw [norm_mul, norm_div, hπv, hP, norm_pushedPoint_secondScale Y hF, hu]
    have h1 := norm_secondScale_lt_gaussRadius Y
    calc ‖((X.ν₂ : K) : Ω)‖ * (‖x i‖ / Y.ru) ≤ Y.ru * (1 / Y.ru) := by
          gcongr
          · exact hx i
      _ = 1 := by field_simp
  set σ : Fin X.e → Ω := fun i => π X.ν₂ * (x i / Y.u)
  have hle : ∀ q : MvPolynomial (Fin X.e) (centerSubring X.C₂), ‖Desingularization.HenselianFunctions.evalPoint π σ q‖ ≤ 1 := by
    intro q
    show ‖eval₂ π σ q‖ ≤ 1
    rw [eval₂_eq']
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun d _ => ?_
    rw [norm_mul, norm_prod]
    refine mul_le_one₀ (hR _).1 (Finset.prod_nonneg fun _ _ => norm_nonneg _) ?_
    refine Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun i _ => ?_
    rw [norm_pow]
    exact pow_le_one₀ (norm_nonneg _) (hσ i)
  refine ⟨hle, fun q hq => ?_⟩
  induction hq using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨r, hr, rfl⟩ := hz
    show ‖eval₂ π σ (C r)‖ < 1
    rw [eval₂_C]
    refine (hR r).2 ?_
    have h := NNReal.coe_lt_coe.2 hr
    simpa [Desingularization.restrict, normValuation, NormedField.valuation_apply] using h
  | zero => simp
  | add x y _ _ hx hy =>
    rw [RingHom.map_add]
    exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt hx hy)
  | smul x y _ hy =>
    rw [smul_eq_mul, map_mul, norm_mul]
    calc ‖Desingularization.HenselianFunctions.evalPoint π σ x‖ * ‖Desingularization.HenselianFunctions.evalPoint π σ y‖ ≤ 1 * ‖Desingularization.HenselianFunctions.evalPoint π σ y‖ :=
          mul_le_mul_of_nonneg_right (hle x) (norm_nonneg _)
      _ < 1 := by rw [one_mul]; exact hy

end
end Desingularization.LogResolution.PushedBall.PushedFamilies.ThetaPush
