import Desingularization.MathlibCompat.RingHom
import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.LogResolution.StableChartRefinement.ChartDynamics
import Desingularization.LogResolution.StableChartRefinement.TestPoints
import Desingularization.LogResolution.StableChartRefinement.IsometricGaussPoints
import Desingularization.LogResolution.StableChartRefinement.PresentedFunctionCompositionSubtraction
import Desingularization.LogResolution.StableChartRefinement.ChartTowerGround
import Desingularization.LogResolution.ValuationCharts.GaussTuples
import Desingularization.LogResolution.ValuationCharts.TrivialValuationDerivations
open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall.ChartDynamics.ChartCompatibility
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.LocalUniformizationCharts

variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
  {K : IntermediateField k Ω}

theorem centerSubring_mono {C C' : ValuationChart (normValuation Ω) K} (h : C.R ≤ C'.R) : centerSubring C ≤ centerSubring C' := fun _ hf => h hf

theorem centerSubring_le_integer (C : ValuationChart (normValuation Ω) K) : centerSubring C ≤ (Desingularization.restrict (normValuation Ω) K).integer := fun _ hf => C.valuation_le_one hf

def chartRingEquiv (C : ValuationChart (normValuation Ω) K) : centerSubring C ≃+* C.R where
  toFun f := ⟨((f : K) : Ω), f.2⟩
  invFun g := ⟨⟨g, C.mem_of_mem_centerRing g.2⟩, g.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

theorem normValuation_algebraMap_eq_one (hB : IsLargeHahnField k Ω) : ∀ c : k, c ≠ 0 → normValuation Ω (algebraMap k Ω c) = 1 := by
  intro c hc
  show NormedField.valuation (algebraMap k Ω c) = 1
  rw [NormedField.valuation_apply]; ext; simpa using hB.triv c hc

theorem eq_of_isPresentedFunction_of_eq_at_gaussPoint [Desingularization.LogResolution.IsPerfectPrimeField k] [CompleteSpace Ω] [IsAlgClosed Ω] (C : ValuationChart (normValuation Ω) K) (hF : IsFull (normValuation Ω) K)
    {P : K →ₐ[k] Ω} (hP : IsIsometricPoint (Desingularization.restrict (normValuation Ω) K) P) {e : ℕ} {s₀ : Fin e → Ω}
    (hs : Desingularization.HenselianFunctions.IsGaussPoint (restrictPoint P (Desingularization.restrict (normValuation Ω) K).integer) s₀) (ν : centerSubring C) (hν : (ν : K) ≠ 0) {g : Subring (centerSubring C)}
    {f f' : (MvPolynomial (Fin e) (centerSubring C) →+* Ω) → Ω} (hf : IsPresentedFunction (g.map MvPolynomial.C) (Desingularization.HenselianFunctions.maximalIdealMvPolynomial (Desingularization.restrict (normValuation Ω) K) (centerSubring C) e) f)
    (hf' : IsPresentedFunction (g.map MvPolynomial.C) (Desingularization.HenselianFunctions.maximalIdealMvPolynomial (Desingularization.restrict (normValuation Ω) K) (centerSubring C) e) f')
    (h0 : f (Desingularization.HenselianFunctions.evalPoint (restrictPoint P (centerSubring C)) fun l => P (ν : K) * s₀ l) = f' (Desingularization.HenselianFunctions.evalPoint (restrictPoint P (centerSubring C)) fun l => P (ν : K) * s₀ l)) :
    ∀ π, Desingularization.HenselianFunctions.IsAdmissible (Desingularization.HenselianFunctions.maximalIdealMvPolynomial (Desingularization.restrict (normValuation Ω) K) (centerSubring C) e) π → f π = f' π := by
  obtain ⟨p, _, _, hk⟩ := Desingularization.LogResolution.LocalUniformizationCharts.exists_prime_charP_and_algebraMap_mem_bot k Ω
  haveI : CharP K p := (K.val : K →+* Ω).charP (K.val : K →+* Ω).injective p
  exact IsPresentedFunction.eq_of_eq_at_gaussPoint p (R := centerSubring C) (Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts.isThickPBasisRing_comap_chartRing p hk C hF) (P : K →+* Ω) hP s₀ ν hν (centerSubring_le_integer C ν.2) hs hf hf' h0

noncomputable def scaleVarsHom {R R' : Subring K} (h : R ≤ R') (r : R') (e : ℕ) :
    MvPolynomial (Fin e) R →+* MvPolynomial (Fin e) R' :=
  eval₂Hom ((C : R' →+* MvPolynomial (Fin e) R').comp (Subring.inclusion h)) fun i => C r * X i

theorem evalPoint_comp_scaleVarsHom {R R' : Subring K} (h : R ≤ R') (r : R') {e : ℕ} (π : R' →+* Ω) (σ : Fin e → Ω) :
    (Desingularization.HenselianFunctions.evalPoint π σ).comp (scaleVarsHom h r e) = Desingularization.HenselianFunctions.evalPoint (π.comp (Subring.inclusion h)) fun i => π r * σ i := by
  apply MvPolynomial.ringHom_ext
  · intro a; simp [scaleVarsHom, Desingularization.HenselianFunctions.evalPoint]
  · intro i; simp [scaleVarsHom, Desingularization.HenselianFunctions.evalPoint]

theorem scaleVarsHom_mem_maximalIdealMvPolynomial {R R' : Subring K} (h : R ≤ R') (r : R') (e : ℕ) :
    ∀ x ∈ Desingularization.HenselianFunctions.maximalIdealMvPolynomial (Desingularization.restrict (normValuation Ω) K) R e, scaleVarsHom h r e x ∈ Desingularization.HenselianFunctions.maximalIdealMvPolynomial (Desingularization.restrict (normValuation Ω) K) R' e := by
  have hle : Desingularization.HenselianFunctions.maximalIdealMvPolynomial (Desingularization.restrict (normValuation Ω) K) R e ≤ (Desingularization.HenselianFunctions.maximalIdealMvPolynomial (Desingularization.restrict (normValuation Ω) K) R' e).comap (scaleVarsHom h r e) := by
    refine Ideal.span_le.2 ?_
    rintro _ ⟨c, hc, rfl⟩
    exact Ideal.subset_span ⟨Subring.inclusion h c, hc, by simp [scaleVarsHom]⟩
  exact fun x hx => hle hx

theorem injective_evalPoint_restrictPoint_smul {P : K →ₐ[k] Ω} {e : ℕ} {s : Fin e → Ω} (hs : Desingularization.HenselianFunctions.IsGaussPoint (restrictPoint P (Desingularization.restrict (normValuation Ω) K).integer) s)
    (R : Subring K) (hR : R ≤ (Desingularization.restrict (normValuation Ω) K).integer) (ν : R) (hν : (ν : K) ≠ 0) :
    Function.Injective (Desingularization.HenselianFunctions.evalPoint (restrictPoint P R) fun l => P (ν : K) * s l) := by
  rw [RingHom.injective_iff_map_eq_zero]
  intro p hp
  let ν' : (Desingularization.restrict (normValuation Ω) K).integer := ⟨ν, hR ν.2⟩
  have hq : Desingularization.HenselianFunctions.evalPoint (restrictPoint P (Desingularization.restrict (normValuation Ω) K).integer) s
      (Desingularization.HenselianFunctions.scaleVars ν' (MvPolynomial.map (Subring.inclusion hR) p)) = 0 := by
    have h1 := congrArg (fun g => g (MvPolynomial.map (Subring.inclusion hR) p))
      (Desingularization.HenselianFunctions.Overconvergence.evalPoint_comp_scaleVars (restrictPoint P (Desingularization.restrict (normValuation Ω) K).integer) s ν')
    have h2 := congrArg (fun g => g p) (Desingularization.HenselianFunctions.Overconvergence.evalPoint_comp_map (restrictPoint P (Desingularization.restrict (normValuation Ω) K).integer)
      (fun l => (restrictPoint P (Desingularization.restrict (normValuation Ω) K).integer) ν' * s l) (Subring.inclusion hR))
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at h1 h2
    rw [h1, h2]
    exact hp
  ext d
  have hg := hs.2 (Desingularization.HenselianFunctions.scaleVars ν' (MvPolynomial.map (Subring.inclusion hR) p)) d
  rw [hq, norm_zero] at hg
  have h0 : restrictPoint P (Desingularization.restrict (normValuation Ω) K).integer ((Desingularization.HenselianFunctions.scaleVars ν' (MvPolynomial.map (Subring.inclusion hR) p)).coeff d) = 0 :=
    norm_le_zero_iff.1 hg
  rw [Desingularization.HenselianFunctions.HenselLemma.coeff_scaleVars, coeff_map] at h0
  have h3 : P ((ν : K) ^ d.degree * ((p.coeff d : R) : K)) = 0 := by
    simpa [restrictPoint, ν'] using h0
  rw [map_eq_zero_iff P (fun a b h => (P : K →+* Ω).injective h)] at h3
  have h4 : coeff d p = 0 := by simpa [hν] using h3
  rw [h4, MvPolynomial.coeff_zero_apply]

end Desingularization.LogResolution.PushedBall.ChartDynamics.ChartCompatibility
