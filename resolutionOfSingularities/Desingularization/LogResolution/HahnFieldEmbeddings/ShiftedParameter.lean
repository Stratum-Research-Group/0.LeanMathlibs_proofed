import Desingularization.LogResolution.HahnFieldEmbeddings.EqualizerSubalgebra
import Desingularization.LogResolution.StableChartRefinement.GenericConjugateOfGaussTuple
import Desingularization.LogResolution.AdjoinedVariables.GaussVariablesRatios
open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.LogResolution.AdditiveWords.PulledPointFunction
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.PushedBall Desingularization.HenselianFunctions Desingularization.LogResolution.PushedBall.ChartDynamics Desingularization.LogResolution.PushedBall.ChartDynamics.Specialization Desingularization.LogResolution.PushedBall.ChartDynamics.Specialization.BallPoints Desingularization.LogResolution.PushedBall.ChartDynamics.GaussStableDynamics Desingularization.LogResolution.PushedBall.ChartDynamics.CompatibleAutomorphisms
open Desingularization.LogResolution.AdditiveWords.IdentityPrinciple

noncomputable section
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω}
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → AutomorphismFamily κg K a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA} {Y : PushedValuationWithFamilies X}

theorem variables_mem_adjoinTuple (Z : GaussExtension Y) (i : Fin (Z.m + 1)) : allGaussVars Z i ∈ adjoinTuple (adjoinTuple K ![Y.u]) Z.b := by
  cases i using Fin.cases with
  | zero => rw [variables_zero]; exact gaussVariable_mem_adjoinTuple Z
  | succ j => rw [variables_succ]; exact gaussVars_mem_adjoinTuple Z j

theorem extendedPoint_variables (Z : GaussExtension Y) (i : Fin (Z.m + 1)) : Z.Qb ⟨allGaussVars Z i, variables_mem_adjoinTuple Z i⟩ = allGaussVars Z i := by
  cases i using Fin.cases with
  | zero =>
    have e : (⟨allGaussVars Z 0, variables_mem_adjoinTuple Z 0⟩ : adjoinTuple (adjoinTuple K ![Y.u]) Z.b) = ⟨Y.u, gaussVariable_mem_adjoinTuple Z⟩ :=
      Subtype.ext (variables_zero Z)
    rw [e, extendedPoint_gaussVariable Z, variables_zero]
  | succ j => exact (Z.Qb_b j _ (variables_succ Z j)).trans (variables_succ Z j).symm

theorem shiftedParameter_eq (Z : GaussExtension Y) (j : Fin Z.m) (c : Fin X.e → Polynomial k) (i : Fin X.e) :
    shiftedParameter Z j c i = (Y.s' i - constantsAtRatio Z j c i) / Y.u := by
  show baseParameter Y i - specializedParameter Z j c (identityPoint Z) i = _
  rw [specializedParameter_identityPoint, sub_div]
  rfl

theorem nnnorm_shiftedParameter_le_radius (hB : IsLargeHahnField k Ω) (Z : GaussExtension Y) {j : Fin Z.m} (hj : Z.r j = Y.ru) (c : Fin X.e → Polynomial k)
    (i : Fin X.e) : ‖shiftedParameter Z j c i‖₊ ≤ X.ρ := by
  have h1 : ‖Y.s' i / Y.u‖ ≤ X.ρ := by exact_mod_cast nnnorm_scaledParams_div_le_radius Y i
  have h2 : ‖constantsAtRatio Z j c i / Y.u‖ ≤ X.ρ := by
    rw [norm_div, GaussStableDynamics.norm_gaussVariable]
    have hr : (0 : ℝ) < Y.ru := by exact_mod_cast Y.ru_pos
    have hρ : (1 : ℝ) < X.ρ * Y.ru := by exact_mod_cast Y.ru_gt
    have hc : ‖constantsAtRatio Z j c i‖ ≤ 1 := norm_constantsAtRatio_le_one (fun c hc => hB.triv c hc) Z hj c i
    rw [div_le_iff₀ hr]; nlinarith
  have e : shiftedParameter Z j c i = Y.s' i / Y.u - constantsAtRatio Z j c i / Y.u := by rw [shiftedParameter_eq, sub_div]
  have : ‖shiftedParameter Z j c i‖ ≤ X.ρ := by
    rw [e, sub_eq_add_neg]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le h1 ?_)
    rw [norm_neg]; exact h2
  exact_mod_cast this

variable {A : Subalgebra k Ω}

theorem gaussVariable_ne_zero (Y : PushedValuationWithFamilies X) : Y.u ≠ 0 := by
  intro h; have hn := nnnorm_gaussVariable Y; rw [h, nnnorm_zero] at hn; exact Y.ru_pos.ne hn

theorem apply_letterVarValue_eq_secondScale_mul_shiftedParameter (Z : GaussExtension Y) {j : Fin Z.m} (hA : ContainsChartGenerators Y A) (c : Fin X.e → Polynomial k)
    (ϑ : adjoinTuple (adjoinTuple K ![Y.u]) Z.b →ₐ[k] Ω) (hTh : IsSpecialisationAt Z j c ϑ) (ψ : A →ₐ[k] Ω) (huA : Y.u ∈ A)
    (hψQb : ∀ (f : adjoinTuple (adjoinTuple K ![Y.u]) Z.b) (f' : A), (f' : Ω) = Z.Qb f → ψ f' = ϑ f)
    (hψd : ∀ i (f' : A), (f' : Ω) = Fin.append a Y.c i → ψ f' = arrowParameterValues Y (constantsAtRatio Z j c) i)
    (π₂ : centerSubalgebraSupAdjoin X.C₂ a →ₐ[k] Ω) (h1 : ∀ r : centerSubring X.C₂, ψ (centerRingHom hA r) = π₂ ⟨((r : K) : Ω), secondChart_centerRing_le_centerSubalgebraAdjoin X r.2⟩) (i : Fin X.e) :
    ψ (letterVarValue hA i) = π₂ ⟨((X.ν₂ : K) : Ω), secondChart_centerRing_le_centerSubalgebraAdjoin X X.ν₂.2⟩ * shiftedParameter Z j c i := by
  have hu0 := gaussVariable_ne_zero Y
  have e : letterVarValue hA i * ⟨Y.u, huA⟩ = centerRingHom hA X.ν₂ * ⟨Y.c i, hA.c i⟩ := by
    apply Subtype.ext
    show secondChartRingHom Y X.ν₂ / Y.u * Y.c i * Y.u = secondChartRingHom Y X.ν₂ * Y.c i
    field_simp
  have e2 := congrArg ψ e
  rw [map_mul, map_mul] at e2
  have hψu : ψ ⟨Y.u, huA⟩ = Y.u := by
    rw [hψQb ⟨allGaussVars Z 0, variables_mem_adjoinTuple Z 0⟩ ⟨Y.u, huA⟩ (by rw [extendedPoint_variables, variables_zero])]
    exact (hTh.2 0 _ rfl).trans (variables_zero Z)
  have hψc : ψ ⟨Y.c i, hA.c i⟩ = Y.s' i - constantsAtRatio Z j c i := by
    rw [hψd (Fin.natAdd N i) ⟨Y.c i, hA.c i⟩ (by rw [Fin.append_right])]
    simp [arrowParameterValues]
  have hh := h1 X.ν₂
  rw [hψu, hψc] at e2
  rw [shiftedParameter_eq]
  have e3 : ψ (letterVarValue hA i) * Y.u = (ψ (centerRingHom hA X.ν₂) * ((Y.s' i - constantsAtRatio Z j c i) / Y.u)) * Y.u := by
    rw [e2]; field_simp
  rw [← hh]
  exact mul_right_cancel₀ hu0 e3

end
end Desingularization.LogResolution.AdditiveWords.PulledPointFunction
