import Desingularization.MathlibCompat.RingHom
import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.ChartPointConjugation
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.HenselianMapEvaluation
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.GaussPointsOfLargeExtensions
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.HenselianFunctionEquality
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Charts.GaussTupleIntegrallyClosed
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Charts.GroundFieldHenselization
open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.ChartSubringScaling
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts

variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
  {K : IntermediateField k Ω}

theorem chartSubring_mono {C C' : ValuationChart (normValuation Ω) K} (h : C.R ≤ C'.R) : chartSubring C ≤ chartSubring C' := fun _ hf => h hf

theorem chartSubring_le_integer (C : ValuationChart (normValuation Ω) K) : chartSubring C ≤ (restrictValuation (normValuation Ω) K).integer := fun _ hf => C.valuation_le_one hf

def chartRingEquiv (C : ValuationChart (normValuation Ω) K) : chartSubring C ≃+* C.R where
  toFun f := ⟨((f : K) : Ω), f.2⟩
  invFun g := ⟨⟨g, C.mem_field_of_mem_ring g.2⟩, g.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

theorem isIntegrallyClosed_chartSubring (hN : ChartRingsNormal k Ω (normValuation Ω)) (C : ValuationChart (normValuation Ω) K) : IsIntegrallyClosed (chartSubring C) := by
  have := AdjoinedChartRings.isIntegrallyClosed_ring_of_isIntegral_mem C (hN K C)
  exact IsIntegrallyClosed.of_equiv (chartRingEquiv C).symm

theorem isGround_of_isLargeExtension (hB : IsLargeExtension k Ω) : GroundFields.IsGround k Ω (normValuation Ω) := hB.ground

noncomputable def scaleVariablesHom {R R' : Subring K} (h : R ≤ R') (r : R') (e : ℕ) :
    MvPolynomial (Fin e) R →+* MvPolynomial (Fin e) R' :=
  eval₂Hom ((C : R' →+* MvPolynomial (Fin e) R').comp (Subring.inclusion h)) fun i => C r * X i

theorem evalPoint_comp_scaleVariablesHom {R R' : Subring K} (h : R ≤ R') (r : R') {e : ℕ} (π : R' →+* Ω) (σ : Fin e → Ω) :
    (evalPoint π σ).comp (scaleVariablesHom h r e) = evalPoint (π.comp (Subring.inclusion h)) fun i => π r * σ i := by
  apply MvPolynomial.ringHom_ext
  · intro a; simp [scaleVariablesHom, evalPoint]
  · intro i; simp [scaleVariablesHom, evalPoint]

theorem scaleVariablesHom_mem_extendedMaximalIdeal {R R' : Subring K} (h : R ≤ R') (r : R') (e : ℕ) :
    ∀ x ∈ extendedMaximalIdeal (restrictValuation (normValuation Ω) K) R e, scaleVariablesHom h r e x ∈ extendedMaximalIdeal (restrictValuation (normValuation Ω) K) R' e := by
  have hle : extendedMaximalIdeal (restrictValuation (normValuation Ω) K) R e ≤ (extendedMaximalIdeal (restrictValuation (normValuation Ω) K) R' e).comap (scaleVariablesHom h r e) := by
    refine Ideal.span_le.2 ?_
    rintro _ ⟨c, hc, rfl⟩
    exact Ideal.subset_span ⟨Subring.inclusion h c, hc, by simp [scaleVariablesHom]⟩
  exact fun x hx => hle hx

theorem evalPoint_injective_of_isGaussPoint {P : K →ₐ[k] Ω} {e : ℕ} {s : Fin e → Ω} (hs : IsGaussPoint (restrictPoint P (restrictValuation (normValuation Ω) K).integer) s)
    (R : Subring K) (hR : R ≤ (restrictValuation (normValuation Ω) K).integer) (ν : R) (hν : (ν : K) ≠ 0) :
    Function.Injective (evalPoint (restrictPoint P R) fun l => P (ν : K) * s l) := by
  rw [RingHom.injective_iff_map_eq_zero]
  intro p hp
  let ν' : (restrictValuation (normValuation Ω) K).integer := ⟨ν, hR ν.2⟩
  have hq : evalPoint (restrictPoint P (restrictValuation (normValuation Ω) K).integer) s
      (scaleVars ν' (MvPolynomial.map (Subring.inclusion hR) p)) = 0 := by
    have h1 := congrArg (fun g => g (MvPolynomial.map (Subring.inclusion hR) p))
      (HenselSolutions.evalPoint_comp_scaleVars (restrictPoint P (restrictValuation (normValuation Ω) K).integer) s ν')
    have h2 := congrArg (fun g => g p) (HenselSolutions.evalPoint_comp_map (restrictPoint P (restrictValuation (normValuation Ω) K).integer)
      (fun l => (restrictPoint P (restrictValuation (normValuation Ω) K).integer) ν' * s l) (Subring.inclusion hR))
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at h1 h2
    rw [h1, h2]
    exact hp
  ext d
  have hg := hs.2 (scaleVars ν' (MvPolynomial.map (Subring.inclusion hR) p)) d
  rw [hq, norm_zero] at hg
  have h0 : restrictPoint P (restrictValuation (normValuation Ω) K).integer ((scaleVars ν' (MvPolynomial.map (Subring.inclusion hR) p)).coeff d) = 0 :=
    norm_le_zero_iff.1 hg
  rw [MultivariateHensel.coeff_scaleVars, coeff_map] at h0
  have h3 : P ((ν : K) ^ d.degree * ((p.coeff d : R) : K)) = 0 := by
    simpa [restrictPoint, ν'] using h0
  rw [map_eq_zero_iff P (fun a b h => (P : K →+* Ω).injective h)] at h3
  have h4 : coeff d p = 0 := by simpa [hν] using h3
  rw [h4, MvPolynomial.coeff_zero_apply]

end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.ChartSubringScaling
