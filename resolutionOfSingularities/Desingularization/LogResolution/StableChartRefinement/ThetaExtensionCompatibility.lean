import Desingularization.LogResolution.StableChartRefinement.ScaledVariables
open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall.ChartDynamics
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.LocalUniformizationCharts Desingularization.LogResolution.PushedBall.ChartDynamics.ChartCompatibility

variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω}
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → AutomorphismFamily κg K a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA}

theorem thetaExtensionsCompatible : ThetaExtensionsCompatible (X := X) := by
  intro hB hCS hAC hPB π hπ π₂ hπ₂ s _ hs b b₃ hbb
  have := hCS
  have := hAC
  have h12 : centerSubring X.C₁ ≤ centerSubring X.C₂ := centerSubring_mono (X.h₂ true).le.1.1
  have h34 : centerSubring X.C₃ ≤ centerSubring X.C₄ := centerSubring_mono X.h₄.le.1.1
  have h24 : centerSubring X.C₂ ≤ centerSubring X.C₄ := (centerSubring_mono (X.h₃ true).le.1.1).trans h34
  have hν3 : ((X.ν₃ : K) : Ω) ≠ 0 := (X.h₃ true).mono.ne_zero
  have hν4 : ((X.ν₄ : K) : Ω) ≠ 0 := X.h₄.mono.ne_zero
  have hν4K : (X.ν₄ : K) ≠ 0 := fun h => hν4 (by rw [h]; rfl)
  have hr : (((X.ν₂ : K) / (X.ν₄ : K) : K) : Ω) ∈ X.C₄.R := by
    have e1 : (((X.ν₂ : K) / (X.ν₄ : K) : K) : Ω) =
        ((X.ν₂ : K) : Ω) / ((X.ν₃ : K) : Ω) * (((X.ν₃ : K) : Ω) / ((X.ν₄ : K) : Ω)) := by
      rw [IntermediateField.coe_div]; field_simp
    rw [e1]
    exact mul_mem (X.h₄.le.1.1 X.ratio.1) X.ratio.2
  let r : centerSubring X.C₄ := ⟨(X.ν₂ : K) / (X.ν₄ : K), hr⟩
  have hrν : r * X.ν₄ = Subring.inclusion h24 X.ν₂ := by
    apply Subtype.ext
    show (X.ν₂ : K) / (X.ν₄ : K) * (X.ν₄ : K) = (X.ν₂ : K)
    field_simp
  set v := Desingularization.restrict (normValuation Ω) K with hv
  let φ := scaleVarsHom h24 r X.e
  have hf2 := (X.h₂ true).hf b (Subring.inclusion h12 b) rfl
  have hfF := ChartPointTower.isPresentedFunctionWithResidue_comp φ (scaleVarsHom_mem_maximalIdealMvPolynomial h24 r X.e)
    (IsPresentedFunction.isGround_groundPolynomial_of_map_C (γ := X.Θ.gr) (fun c hc => h12 ((X.h₂ true).gr_le c hc)) h24 φ fun x => by simp [φ, scaleVarsHom]) hf2
  have hfG := X.h₄.hf b₃ (Subring.inclusion h34 b₃) rfl
  obtain ⟨⟨P, hP⟩, hG⟩ := LeadingTermTrivialLetterExtends.hasIsometricGaussPoints_of_isLargeHahnField hB K X.isSmall
  obtain ⟨s₀, hs₀⟩ := hG P hP X.e
  let π₀ := Desingularization.HenselianFunctions.evalPoint (restrictPoint P (centerSubring X.C₄)) fun l => P (X.ν₄ : K) * s₀ l
  have hadm0 : Desingularization.HenselianFunctions.IsAdmissible (Desingularization.HenselianFunctions.maximalIdealMvPolynomial v (centerSubring X.C₄) X.e) π₀ := by
    refine PointExtension.isAdmissible_evalPoint_of_norm_le_one (centerSubring X.C₄) _ (fun r => ⟨?_, fun h => ?_⟩) _ (fun l => ?_)
    · have : ‖P (r : K)‖₊ ≤ 1 := (hP r).trans_le (centerSubring_le_integer X.C₄ r.2)
      exact_mod_cast this
    · have : ‖P (r : K)‖₊ < 1 := (hP r).trans_lt h
      exact_mod_cast this
    · rw [norm_mul]
      have : ‖P (X.ν₄ : K)‖₊ ≤ 1 := (hP _).trans_le (centerSubring_le_integer X.C₄ X.ν₄.2)
      exact mul_le_one₀ (by exact_mod_cast this) (norm_nonneg _) (hs₀.1 l)
  have hinj : Function.Injective π₀ := injective_evalPoint_restrictPoint_smul hs₀ (centerSubring X.C₄) (centerSubring_le_integer X.C₄) X.ν₄ hν4K
  have h0 : X.T₂ true (π₀.comp φ) b = X.T₄ π₀ b₃ := by
    have e1 : π₀.comp φ = Desingularization.HenselianFunctions.evalPoint (restrictPoint P (centerSubring X.C₂)) fun l => P (X.ν₂ : K) * s₀ l := by
      rw [evalPoint_comp_scaleVarsHom]
      congr 1
      funext i
      rw [← mul_assoc]
      change P ((r : K)) * P (X.ν₄ : K) * s₀ i = _
      rw [← map_mul]
      have : (r : K) * (X.ν₄ : K) = (X.ν₂ : K) := congrArg Subtype.val hrν
      rw [this]
    rw [e1, (X.h₂ true).act P s₀ hP hs₀.1, X.h₄.act P s₀ hP hs₀.1]
    simp only [restrictPoint, RingHom.comp_apply, Subring.coe_subtype, hbb]
    rfl
  have key := eq_of_isPresentedFunction_of_eq_at_gaussPoint X.C₄ X.full hP hs₀ X.ν₄ hν4K ⟨_, hfF⟩ ⟨_, hfG⟩ h0
  let π' := Desingularization.HenselianFunctions.evalPoint π fun i => π X.ν₄ * s i
  have hadm : Desingularization.HenselianFunctions.IsAdmissible (Desingularization.HenselianFunctions.maximalIdealMvPolynomial v (centerSubring X.C₄) X.e) π' := by
    refine PointExtension.isAdmissible_evalPoint_of_norm_le_one (centerSubring X.C₄) π (fun f => ⟨hπ.1 f, fun h => hπ.2 f (Ideal.subset_span ?_)⟩) _ hs
    show ‖((f : K) : Ω)‖ < 1
    have : ‖((f : K) : Ω)‖₊ < 1 := h
    exact_mod_cast this
  have e2 : π'.comp φ = Desingularization.HenselianFunctions.evalPoint π₂ fun i => π₂ X.ν₂ * s i := by
    rw [evalPoint_comp_scaleVarsHom]
    have e3 : π.comp (Subring.inclusion h24) = π₂ := by
      ext x; exact (hπ₂ x (Subring.inclusion h24 x) rfl).symm
    rw [e3]
    congr 1
    funext i
    rw [← mul_assoc, ← map_mul, hrν, ← e3]
    rfl
  have := key π' hadm
  simp only [π'] at this
  rw [← e2]
  exact this

end Desingularization.LogResolution.PushedBall.ChartDynamics
