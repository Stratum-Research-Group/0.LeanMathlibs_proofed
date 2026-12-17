import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.LocalUniformization.GaussTuples.AdjoinedField
open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallNormStability.FamilyConjugation.AdditiveSystemSolutions.GaussOfRadiusOne
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ParameterFamily K a}
  {ℓA : Fin nA → Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.EntireLetter k (Desingularization.SemistableReduction.TerminalPresentations.restrictValuation (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) K) Ω 1} {X : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ChartTower p K a FF ℓA} {Y : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PushedValuationData X}

theorem identityPoint_zero_eq_var (Z : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.LaterGaussExtension Y) : (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.identityPoint Z).2 0 = Y.u := by simp [Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.identityPoint, Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.allVars]

theorem isGaussOfRadiusOne_of_isGenericParameter (Z : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.LaterGaussExtension Y) (x : Fin X.e → Ω) (hx : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.IsGenericParameter Z (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.identityPoint Z) x) :
    Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallNormStability.FamilyConjugation.AdditiveSystemSolutions.GaussOfRadiusOne.IsGaussOfRadiusOne (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallNormStability.FamilyConjugation.adjoinedField Z : Set Ω) (fun i => x i * Y.u) ∧ ∀ i, ‖x i * Y.u‖ ≤ 1 := by
  have e := Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallNormStability.FamilyConjugation.AdditiveSystemSolutions.GaussOfRadiusOne.identityPoint_zero_eq_var Z
  refine ⟨fun q hq d => ?_, fun i => by rw [← e]; exact hx.2.1 i⟩
  have h := Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.ValueRing.norm_coeff_le_norm_eval_of_mem_closure (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.ValueRing.valueRing Z (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.identityPoint Z)) _ (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.ValueRing.norm_coeff_le_norm_eval_valueRing Z _ x hx) q
    (fun d => Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.ValueRing.apply_mem_valueField_adjoinParams Z (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.identityPoint Z) (AlgEquiv.refl) (fun f => rfl) (fun i => rfl)
      ⟨q.coeff d, hq d⟩) d
  rw [e] at h
  exact h

theorem isGenericParameter_of_isGaussOfRadiusOne (Z : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.LaterGaussExtension Y) (x : Fin X.e → Ω) (hG : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallNormStability.FamilyConjugation.AdditiveSystemSolutions.GaussOfRadiusOne.IsGaussOfRadiusOne (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallNormStability.FamilyConjugation.adjoinedField Z : Set Ω) (fun i => x i * Y.u))
    (hb : ∀ i, ‖x i * Y.u‖ ≤ 1) : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.IsGenericParameter Z (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.identityPoint Z) x := by
  have e := Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallNormStability.FamilyConjugation.AdditiveSystemSolutions.GaussOfRadiusOne.identityPoint_zero_eq_var Z
  refine ⟨by rw [e], fun i => by rw [e]; exact hb i, fun q d => ?_⟩
  show ‖eval₂ ((Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.productChartRing X.C₁ a).val : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.productChartRing X.C₁ a →+* Ω) (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.allVars Z) (q.coeff d)‖ ≤
    ‖eval₂ (eval₂Hom ((Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.productChartRing X.C₁ a).val : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.productChartRing X.C₁ a →+* Ω) (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.allVars Z))
      (fun i => x i * (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.identityPoint Z).2 0) q‖
  rw [e]
  have h := hG (map (eval₂Hom ((Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.productChartRing X.C₁ a).val : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.productChartRing X.C₁ a →+* Ω) (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.allVars Z)) q)
    (fun d => by rw [coeff_map]; exact Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallNormStability.FamilyConjugation.eval₂_variables_mem_adjoinedField Z _) d
  rw [coeff_map, eval_map] at h
  exact h

end Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallNormStability.FamilyConjugation.AdditiveSystemSolutions.GaussOfRadiusOne
