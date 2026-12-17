import Desingularization.LogResolution.HahnFieldEmbeddings.ExtendedPointGaussVariable
import Desingularization.LogResolution.HahnFieldEmbeddings.LocalSubalgebraPrinciples
import Desingularization.LogResolution.StableChartRefinement.RelativelyClose
open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.LogResolution.AdditiveWords.ShiftedParameterNorm
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.PushedBall Desingularization.HenselianFunctions Desingularization.LogResolution.PushedBall.ChartDynamics Desingularization.LogResolution.PushedBall.ChartDynamics.Specialization Desingularization.LogResolution.PushedBall.ChartDynamics.Specialization.BallPoints Desingularization.LogResolution.PushedBall.ChartDynamics.GaussStableDynamics Desingularization.LogResolution.PushedBall.ChartDynamics.CompatibleAutomorphisms
open Desingularization.LogResolution.AdditiveWords.IdentityPrinciple

noncomputable section
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω} [Desingularization.LogResolution.IsPerfectPrimeField k]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → AutomorphismFamily κg K a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA} {Y : PushedValuationWithFamilies X}

theorem shiftedParameter_mul_gaussVariable (Z : GaussExtension Y) (j : Fin Z.m) (c : Fin X.e → Polynomial k) (i : Fin X.e) :
    shiftedParameter Z j c i * Y.u = Y.s' i - constantsAtRatio Z j c i := by
  have hu : Y.u ≠ 0 := LocalHenselizationCharts.gaussVariable_ne_zero Y
  show (Y.s' i / Y.u - Polynomial.aeval (allGaussVars Z j.succ / allGaussVars Z 0) (c i) / allGaussVars Z 0) * Y.u = _
  rw [variables_zero, variables_succ, sub_mul, div_mul_cancel₀ _ hu, div_mul_cancel₀ _ hu]
  rfl

theorem norm_le_one_and_norm_sub_arrowParameterValues_lt_one (Z : GaussExtension Y) (j : Fin Z.m) (c : Fin X.e → Polynomial k) (π₁ π₁' : centerSubalgebraSupAdjoin Z.R₁ a →ₐ[k] Ω)
    (hπ₁ : IsCentredPoint (centerSubalgebraSupAdjoin Z.R₁ a) Z.R₁.x π₁) (hπ₁' : IsCentredPoint (centerSubalgebraSupAdjoin Z.R₁ a) Z.R₁.x π₁') (hInUnitBall : IsInUnitBallOf Z.R₁.x π₁ π₁')
    (hπ₁a : ∀ i (f : centerSubalgebraSupAdjoin Z.R₁ a), (f : Ω) = a i → π₁ f = a i)
    (hu : Y.u ∈ centerSubalgebraSupAdjoin Z.R₁ a) (hπ₁u : π₁ ⟨Y.u, hu⟩ = Y.u) (q : Ω) (hq : π₁' ⟨Y.u, hu⟩ = q)
    (hd0 : ∀ i, ‖arrowParameterValues Y (constantsAtRatio Z j c) i‖ ≤ 1) (v : Fin (N + X.e) → Ω)
    (hv : v = Fin.append (fun i => π₁' ⟨a i, apply_mem_centerSubalgebraAdjoin Z.R₁ i⟩) (fun i => shiftedParameter Z j c i * q)) :
    (∀ i, ‖v i‖ ≤ 1) ∧ ∀ i, ‖v i - arrowParameterValues Y (constantsAtRatio Z j c) i‖ < 1 := by
  subst hv
  have hmono : Z.R₁.IsMonomial ((⟨Y.u, hu⟩ : centerSubalgebraSupAdjoin Z.R₁ a) : Ω) := Z.mono.1
  have hrel := isRelativelyClose_of_isMonomial π₁ π₁' hπ₁ hInUnitBall ⟨Y.u, hu⟩ hmono
  rw [CompatibleAutomorphisms.IsRelativelyClose, hπ₁u, hq] at hrel
  have h2 : ∀ i, ‖Fin.append (fun i => π₁' ⟨a i, apply_mem_centerSubalgebraAdjoin Z.R₁ i⟩) (fun i => shiftedParameter Z j c i * q) i - arrowParameterValues Y (constantsAtRatio Z j c) i‖ < 1 := by
    intro i
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · simp only [arrowParameterValues, Fin.append_left]
      have h := LocalHenselizationNorms.norm_sub_lt_one_of_isInUnitBallOf hInUnitBall ⟨a i, apply_mem_centerSubalgebraAdjoin Z.R₁ i⟩
      rwa [hπ₁a i _ rfl] at h
    · simp only [arrowParameterValues, Fin.append_right]
      rw [← shiftedParameter_mul_gaussVariable, ← mul_sub, norm_mul]
      by_cases h0 : shiftedParameter Z j c i = 0
      · rw [h0, norm_zero, zero_mul]; exact one_pos
      · calc ‖shiftedParameter Z j c i‖ * ‖q - Y.u‖ < ‖shiftedParameter Z j c i‖ * ‖Y.u‖ :=
            mul_lt_mul_of_pos_left hrel (norm_pos_iff.2 h0)
          _ = ‖arrowParameterValues Y (constantsAtRatio Z j c) (Fin.natAdd N i)‖ := by
            rw [← norm_mul, shiftedParameter_mul_gaussVariable]; simp only [arrowParameterValues, Fin.append_right]
          _ ≤ 1 := hd0 _
  refine ⟨fun i => ?_, h2⟩
  have e : Fin.append (fun i => π₁' ⟨a i, apply_mem_centerSubalgebraAdjoin Z.R₁ i⟩) (fun i => shiftedParameter Z j c i * q) i =
      (Fin.append (fun i => π₁' ⟨a i, apply_mem_centerSubalgebraAdjoin Z.R₁ i⟩) (fun i => shiftedParameter Z j c i * q) i - arrowParameterValues Y (constantsAtRatio Z j c) i) + arrowParameterValues Y (constantsAtRatio Z j c) i := by ring
  rw [e]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (h2 i).le (hd0 i))

end
end Desingularization.LogResolution.AdditiveWords.ShiftedParameterNorm
