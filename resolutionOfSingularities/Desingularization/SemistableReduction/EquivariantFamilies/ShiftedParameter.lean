import Desingularization.SemistableReduction.EquivariantFamilies.ExtendedEmbeddingParameter
import Desingularization.SemistableReduction.EquivariantFamilies.HenselianRepresentationProperties
import Desingularization.SemistableReduction.StableCharts.RelativelyClose
open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.EquivariantActions.ShiftedParameter
open Desingularization.SemistableReduction.LocalMonomialization Desingularization.SemistableReduction.FormalFlows Desingularization.HenselianFunctions Desingularization.SemistableReduction.FormalFlows.TowerExtensions Desingularization.SemistableReduction.FormalFlows.TowerExtensions.Specialization Desingularization.SemistableReduction.FormalFlows.TowerExtensions.Specialization.GenericBallPoints Desingularization.SemistableReduction.FormalFlows.TowerExtensions.GenericShiftDynamics Desingularization.SemistableReduction.FormalFlows.TowerExtensions.CompatibleAutomorphisms
open Desingularization.SemistableReduction.EquivariantActions.HenselianRepresentation

noncomputable section
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → IsometricFamily K a}
  {ℓA : Fin nA → HenselianPointAction k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTowerData p K a FF ℓA} {Y : PushedValuation X}

theorem shiftedParam_mul_parameter (Z : LaterGaussExtension Y) (j : Fin Z.m) (c : Fin X.e → Polynomial k) (i : Fin X.e) :
    shiftedParam Z j c i * Y.u = Y.s' i - polynomialConstants Z j c i := by
  have hu : Y.u ≠ 0 := LocalHenselizationBoundary.parameter_ne_zero Y
  show (Y.s' i / Y.u - Polynomial.aeval (parameterAndGaussVariables Z j.succ / parameterAndGaussVariables Z 0) (c i) / parameterAndGaussVariables Z 0) * Y.u = _
  rw [variables_zero, variables_succ, sub_mul, div_mul_cancel₀ _ hu, div_mul_cancel₀ _ hu]
  rfl

theorem norm_le_one_and_norm_sub_parameterValues_lt_one (Z : LaterGaussExtension Y) (j : Fin Z.m) (c : Fin X.e → Polynomial k) (π₁ π₁' : productChartRing Z.R₁ a →ₐ[k] Ω)
    (hπ₁ : IsCentredPoint (productChartRing Z.R₁ a) Z.R₁.x π₁) (hπ₁' : IsCentredPoint (productChartRing Z.R₁ a) Z.R₁.x π₁') (hInUnitBall : InUnitBallOf Z.R₁.x π₁ π₁')
    (hπ₁a : ∀ i (f : productChartRing Z.R₁ a), (f : Ω) = a i → π₁ f = a i)
    (hu : Y.u ∈ productChartRing Z.R₁ a) (hπ₁u : π₁ ⟨Y.u, hu⟩ = Y.u) (q : Ω) (hq : π₁' ⟨Y.u, hu⟩ = q)
    (hd0 : ∀ i, ‖parameterValues Y (polynomialConstants Z j c) i‖ ≤ 1) (v : Fin (N + X.e) → Ω)
    (hv : v = Fin.append (fun i => π₁' ⟨a i, tuple_mem_productChartRing Z.R₁ i⟩) (fun i => shiftedParam Z j c i * q)) :
    (∀ i, ‖v i‖ ≤ 1) ∧ ∀ i, ‖v i - parameterValues Y (polynomialConstants Z j c) i‖ < 1 := by
  subst hv
  have hmono : Z.R₁.IsMonomial ((⟨Y.u, hu⟩ : productChartRing Z.R₁ a) : Ω) := Z.mono.1
  have hrel := isRelativelyClose_of_isMonomial_of_inUnitBallOf π₁ π₁' hπ₁ hInUnitBall ⟨Y.u, hu⟩ hmono
  rw [CompatibleAutomorphisms.IsRelativelyClose, hπ₁u, hq] at hrel
  have h2 : ∀ i, ‖Fin.append (fun i => π₁' ⟨a i, tuple_mem_productChartRing Z.R₁ i⟩) (fun i => shiftedParam Z j c i * q) i - parameterValues Y (polynomialConstants Z j c) i‖ < 1 := by
    intro i
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · simp only [parameterValues, Fin.append_left]
      have h := hInUnitBall.1 ⟨a i, tuple_mem_productChartRing Z.R₁ i⟩
      rwa [hπ₁a i _ rfl] at h
    · simp only [parameterValues, Fin.append_right]
      rw [← shiftedParam_mul_parameter, ← mul_sub, norm_mul]
      by_cases h0 : shiftedParam Z j c i = 0
      · rw [h0, norm_zero, zero_mul]; exact one_pos
      · calc ‖shiftedParam Z j c i‖ * ‖q - Y.u‖ < ‖shiftedParam Z j c i‖ * ‖Y.u‖ :=
            mul_lt_mul_of_pos_left hrel (norm_pos_iff.2 h0)
          _ = ‖parameterValues Y (polynomialConstants Z j c) (Fin.natAdd N i)‖ := by
            rw [← norm_mul, shiftedParam_mul_parameter]; simp only [parameterValues, Fin.append_right]
          _ ≤ 1 := hd0 _
  refine ⟨fun i => ?_, h2⟩
  have e : Fin.append (fun i => π₁' ⟨a i, tuple_mem_productChartRing Z.R₁ i⟩) (fun i => shiftedParam Z j c i * q) i =
      (Fin.append (fun i => π₁' ⟨a i, tuple_mem_productChartRing Z.R₁ i⟩) (fun i => shiftedParam Z j c i * q) i - parameterValues Y (polynomialConstants Z j c) i) + parameterValues Y (polynomialConstants Z j c) i := by ring
  rw [e]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (h2 i).le (hd0 i))

end
end Desingularization.SemistableReduction.EquivariantActions.ShiftedParameter
