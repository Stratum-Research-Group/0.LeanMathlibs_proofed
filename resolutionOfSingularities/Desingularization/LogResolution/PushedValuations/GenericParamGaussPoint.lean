import Desingularization.LogResolution.PushedValuations.AdjoinedFieldMembership
open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall.StableToricRefinement.FamilyEquivariance.AdditiveSystems.GenericSolution
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω}
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → AutomorphismFamily κg K a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA} {Y : PushedValuationWithFamilies X}
variable [Desingularization.LogResolution.IsPerfectPrimeField k]

theorem identityPoint_snd_zero (Z : GaussExtension Y) : (ChartDynamics.identityPoint Z).2 0 = Y.u := by simp [ChartDynamics.identityPoint, ChartDynamics.allGaussVars]

theorem isGaussPointRadiusOne_of_isGenericParam (Z : GaussExtension Y) (x : Fin X.e → Ω) (hx : ChartDynamics.IsGenericParam Z (ChartDynamics.identityPoint Z) x) :
    IsGaussPointRadiusOne (FamilyEquivariance.adjoinedField Z : Set Ω) (fun i => x i * Y.u) ∧ ∀ i, ‖x i * Y.u‖ ≤ 1 := by
  have e := identityPoint_snd_zero Z
  refine ⟨fun q hq d => ?_, fun i => by rw [← e]; exact hx.2.1 i⟩
  have h := ChartDynamics.GaussStableDynamics.ValueField.norm_coeff_le_norm_eval_of_mem_closure (ChartDynamics.GaussStableDynamics.ValueField.valueRing Z (ChartDynamics.identityPoint Z)) _ (ChartDynamics.GaussStableDynamics.ValueField.norm_coeff_le_norm_eval_mul Z _ x hx) q
    (fun d => ChartDynamics.GaussStableDynamics.ValueField.mem_valueField_of_isConjugateOfIdentity Z (ChartDynamics.identityPoint Z) (AlgEquiv.refl) (fun f => rfl) (fun i => rfl)
      ⟨q.coeff d, hq d⟩) d
  rw [e] at h
  exact h

theorem isGenericParam_of_isGaussPointRadiusOne (Z : GaussExtension Y) (x : Fin X.e → Ω) (hG : IsGaussPointRadiusOne (FamilyEquivariance.adjoinedField Z : Set Ω) (fun i => x i * Y.u))
    (hb : ∀ i, ‖x i * Y.u‖ ≤ 1) : ChartDynamics.IsGenericParam Z (ChartDynamics.identityPoint Z) x := by
  have e := identityPoint_snd_zero Z
  refine ⟨by rw [e], fun i => by rw [e]; exact hb i, fun q d => ?_⟩
  show ‖eval₂ ((centerSubalgebraSupAdjoin X.C₁ a).val : centerSubalgebraSupAdjoin X.C₁ a →+* Ω) (ChartDynamics.allGaussVars Z) (q.coeff d)‖ ≤
    ‖eval₂ (eval₂Hom ((centerSubalgebraSupAdjoin X.C₁ a).val : centerSubalgebraSupAdjoin X.C₁ a →+* Ω) (ChartDynamics.allGaussVars Z))
      (fun i => x i * (ChartDynamics.identityPoint Z).2 0) q‖
  rw [e]
  have h := hG (map (eval₂Hom ((centerSubalgebraSupAdjoin X.C₁ a).val : centerSubalgebraSupAdjoin X.C₁ a →+* Ω) (ChartDynamics.allGaussVars Z)) q)
    (fun d => by rw [coeff_map]; exact FamilyEquivariance.eval₂_variables_mem_adjoinedField Z _) d
  rw [coeff_map, eval_map] at h
  exact h

end Desingularization.LogResolution.PushedBall.StableToricRefinement.FamilyEquivariance.AdditiveSystems.GenericSolution
