import Desingularization.SemistableReduction.EquivariantFamilies.EqualizerSubalgebra
import Desingularization.SemistableReduction.StableCharts.ShiftLiesOver
import Desingularization.SemistableReduction.GoodOpenLoci.SpecializedParameter
open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.EquivariantActions.MapsIntoGaussBall
open Desingularization.SemistableReduction.LocalMonomialization Desingularization.SemistableReduction.FormalFlows Desingularization.HenselianFunctions Desingularization.SemistableReduction.FormalFlows.TowerExtensions Desingularization.SemistableReduction.FormalFlows.TowerExtensions.Specialization Desingularization.SemistableReduction.FormalFlows.TowerExtensions.Specialization.GenericBallPoints Desingularization.SemistableReduction.FormalFlows.TowerExtensions.GenericShiftDynamics Desingularization.SemistableReduction.FormalFlows.TowerExtensions.CompatibleAutomorphisms
open Desingularization.SemistableReduction.EquivariantActions.HenselianRepresentation

noncomputable section
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → IsometricFamily K a}
  {ℓA : Fin nA → HenselianPointAction k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTowerData p K a FF ℓA} {Y : PushedValuation X}

theorem variables_mem_adjoinTuple (Z : LaterGaussExtension Y) (i : Fin (Z.m + 1)) : parameterAndGaussVariables Z i ∈ adjoinTuple (adjoinTuple K ![Y.u]) Z.b := by
  cases i using Fin.cases with
  | zero => rw [variables_zero]; exact parameter_mem_adjoinTuple Z
  | succ j => rw [variables_succ]; exact gaussVariables_mem_adjoinTuple Z j

theorem extendedEmbedding_variables (Z : LaterGaussExtension Y) (i : Fin (Z.m + 1)) : Z.Qb ⟨parameterAndGaussVariables Z i, variables_mem_adjoinTuple Z i⟩ = parameterAndGaussVariables Z i := by
  cases i using Fin.cases with
  | zero =>
    have e : (⟨parameterAndGaussVariables Z 0, variables_mem_adjoinTuple Z 0⟩ : adjoinTuple (adjoinTuple K ![Y.u]) Z.b) = ⟨Y.u, parameter_mem_adjoinTuple Z⟩ :=
      Subtype.ext (variables_zero Z)
    rw [e, extendedEmbedding_parameter Z, variables_zero]
  | succ j => exact (Z.Qb_b j _ (variables_succ Z j)).trans (variables_succ Z j).symm

theorem shiftedParam_eq (Z : LaterGaussExtension Y) (j : Fin Z.m) (c : Fin X.e → Polynomial k) (i : Fin X.e) :
    shiftedParam Z j c i = (Y.s' i - polynomialConstants Z j c i) / Y.u := by
  show baseParam Y i - specializedParam Z j c (identityPoint Z) i = _
  rw [specializedParam_identityPoint, sub_div]
  rfl

theorem nnnorm_shiftedParam_le_radius (hB : LargeField k Ω) (Z : LaterGaussExtension Y) {j : Fin Z.m} (hj : Z.r j = Y.ru) (c : Fin X.e → Polynomial k)
    (i : Fin X.e) : ‖shiftedParam Z j c i‖₊ ≤ X.ρ := by
  have h1 : ‖Y.s' i / Y.u‖ ≤ X.ρ := by exact_mod_cast nnnorm_pushVariables_div_parameter_le_radius Y i
  have h2 : ‖polynomialConstants Z j c i / Y.u‖ ≤ X.ρ := by
    rw [norm_div, GenericShiftDynamics.norm_parameter]
    have hr : (0 : ℝ) < Y.ru := by exact_mod_cast Y.ru_pos
    have hρ : (1 : ℝ) < X.ρ * Y.ru := by exact_mod_cast Y.ru_gt
    have hc : ‖polynomialConstants Z j c i‖ ≤ 1 := norm_polynomialConstants_le_one (fun c hc => hB.triv c hc) Z hj c i
    rw [div_le_iff₀ hr]; nlinarith
  have e : shiftedParam Z j c i = Y.s' i / Y.u - polynomialConstants Z j c i / Y.u := by rw [shiftedParam_eq, sub_div]
  have : ‖shiftedParam Z j c i‖ ≤ X.ρ := by
    rw [e, sub_eq_add_neg]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le h1 ?_)
    rw [norm_neg]; exact h2
  exact_mod_cast this

variable {A : Subalgebra k Ω}

theorem parameter_ne_zero (Y : PushedValuation X) : Y.u ≠ 0 := by
  intro h; have hn := nnnorm_parameter Y; rw [h, nnnorm_zero] at hn; exact Y.ru_pos.ne hn

theorem apply_scaledTranslation_of_isSpecializationMap (Z : LaterGaussExtension Y) {j : Fin Z.m} (hA : ContainsPushedGenerators Y A) (c : Fin X.e → Polynomial k)
    (ϑ : adjoinTuple (adjoinTuple K ![Y.u]) Z.b →ₐ[k] Ω) (hTh : IsSpecializationMap Z j c ϑ) (ψ : A →ₐ[k] Ω) (huA : Y.u ∈ A)
    (hψQb : ∀ (f : adjoinTuple (adjoinTuple K ![Y.u]) Z.b) (f' : A), (f' : Ω) = Z.Qb f → ψ f' = ϑ f)
    (hψd : ∀ i (f' : A), (f' : Ω) = Fin.append a Y.c i → ψ f' = parameterValues Y (polynomialConstants Z j c) i)
    (π₂ : productChartRing X.C₂ a →ₐ[k] Ω) (h1 : ∀ r : chartSubring X.C₂, ψ (chartSubringHom hA r) = π₂ ⟨((r : K) : Ω), secondChart_localRing_le_productChartRing X r.2⟩) (i : Fin X.e) :
    ψ (scaledTranslation hA i) = π₂ ⟨((X.ν₂ : K) : Ω), secondChart_localRing_le_productChartRing X X.ν₂.2⟩ * shiftedParam Z j c i := by
  have hu0 := parameter_ne_zero Y
  have e : scaledTranslation hA i * ⟨Y.u, huA⟩ = chartSubringHom hA X.ν₂ * ⟨Y.c i, hA.c i⟩ := by
    apply Subtype.ext
    show secondChartRingHom Y X.ν₂ / Y.u * Y.c i * Y.u = secondChartRingHom Y X.ν₂ * Y.c i
    field_simp
  have e2 := congrArg ψ e
  rw [map_mul, map_mul] at e2
  have hψu : ψ ⟨Y.u, huA⟩ = Y.u := by
    rw [hψQb ⟨parameterAndGaussVariables Z 0, variables_mem_adjoinTuple Z 0⟩ ⟨Y.u, huA⟩ (by rw [extendedEmbedding_variables, variables_zero])]
    exact (hTh.2 0 _ rfl).trans (variables_zero Z)
  have hψc : ψ ⟨Y.c i, hA.c i⟩ = Y.s' i - polynomialConstants Z j c i := by
    rw [hψd (Fin.natAdd N i) ⟨Y.c i, hA.c i⟩ (by rw [Fin.append_right])]
    simp [parameterValues]
  have hh := h1 X.ν₂
  rw [hψu, hψc] at e2
  rw [shiftedParam_eq]
  have e3 : ψ (scaledTranslation hA i) * Y.u = (ψ (chartSubringHom hA X.ν₂) * ((Y.s' i - polynomialConstants Z j c i) / Y.u)) * Y.u := by
    rw [e2]; field_simp
  rw [← hh]
  exact mul_right_cancel₀ hu0 e3

end
end Desingularization.SemistableReduction.EquivariantActions.MapsIntoGaussBall
