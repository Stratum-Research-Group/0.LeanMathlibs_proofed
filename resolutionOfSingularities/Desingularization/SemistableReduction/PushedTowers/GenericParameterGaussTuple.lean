import Desingularization.SemistableReduction.PushedTowers.AdjoinedFieldMembership
open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FormalFlows.StableToricRefinement.ConjugationFamilies.AdditiveSystems.GenericSolutions
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → IsometricFamily K a}
  {ℓA : Fin nA → HenselianPointAction k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTowerData p K a FF ℓA} {Y : PushedValuation X}

theorem identityPoint_snd_zero_eq_parameter (Z : LaterGaussExtension Y) : (TowerExtensions.identityPoint Z).2 0 = Y.u := by simp [TowerExtensions.identityPoint, TowerExtensions.parameterAndGaussVariables]

theorem isGaussTupleRadiusOne_of_isGenericParameter (Z : LaterGaussExtension Y) (x : Fin X.e → Ω) (hx : TowerExtensions.IsGenericParameter Z (TowerExtensions.identityPoint Z) x) :
    IsGaussTupleRadiusOne (ConjugationFamilies.adjoinedField Z : Set Ω) (fun i => x i * Y.u) ∧ ∀ i, ‖x i * Y.u‖ ≤ 1 := by
  have e := identityPoint_snd_zero_eq_parameter Z
  refine ⟨fun q hq d => ?_, fun i => by rw [← e]; exact hx.2.1 i⟩
  have h := TowerExtensions.GenericShiftDynamics.ValueRingClosure.norm_coeff_le_norm_eval_of_mem_closure (TowerExtensions.GenericShiftDynamics.ValueRingClosure.valueRing Z (TowerExtensions.identityPoint Z)) _ (TowerExtensions.GenericShiftDynamics.ValueRingClosure.norm_coeff_le_norm_eval_of_isGenericParameter Z _ x hx) q
    (fun d => TowerExtensions.GenericShiftDynamics.ValueRingClosure.mem_valueField_of_isConjugateOfIdentity Z (TowerExtensions.identityPoint Z) (AlgEquiv.refl) (fun f => rfl) (fun i => rfl)
      ⟨q.coeff d, hq d⟩) d
  rw [e] at h
  exact h

theorem isGenericParameter_of_isGaussTupleRadiusOne (Z : LaterGaussExtension Y) (x : Fin X.e → Ω) (hG : IsGaussTupleRadiusOne (ConjugationFamilies.adjoinedField Z : Set Ω) (fun i => x i * Y.u))
    (hb : ∀ i, ‖x i * Y.u‖ ≤ 1) : TowerExtensions.IsGenericParameter Z (TowerExtensions.identityPoint Z) x := by
  have e := identityPoint_snd_zero_eq_parameter Z
  refine ⟨by rw [e], fun i => by rw [e]; exact hb i, fun q d => ?_⟩
  show ‖eval₂ ((productChartRing X.C₁ a).val : productChartRing X.C₁ a →+* Ω) (TowerExtensions.parameterAndGaussVariables Z) (q.coeff d)‖ ≤
    ‖eval₂ (eval₂Hom ((productChartRing X.C₁ a).val : productChartRing X.C₁ a →+* Ω) (TowerExtensions.parameterAndGaussVariables Z))
      (fun i => x i * (TowerExtensions.identityPoint Z).2 0) q‖
  rw [e]
  have h := hG (map (eval₂Hom ((productChartRing X.C₁ a).val : productChartRing X.C₁ a →+* Ω) (TowerExtensions.parameterAndGaussVariables Z)) q)
    (fun d => by rw [coeff_map]; exact ConjugationFamilies.eval₂_variables_mem_adjoinedField Z _) d
  rw [coeff_map, eval_map] at h
  exact h

end Desingularization.SemistableReduction.FormalFlows.StableToricRefinement.ConjugationFamilies.AdditiveSystems.GenericSolutions
