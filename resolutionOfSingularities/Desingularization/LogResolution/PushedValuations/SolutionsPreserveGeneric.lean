import Desingularization.LogResolution.PushedValuations.LeadingCoeffMatrixDet
open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall.StableToricRefinement.FamilyEquivariance.AdditiveSystems
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω}
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → AutomorphismFamily κg K a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA} {Y : PushedValuationWithFamilies X}
variable [Desingularization.LogResolution.IsPerfectPrimeField k]
open Desingularization.LogResolution.PushedBall.StableToricRefinement.FamilyEquivariance.AdditiveSystems.GenericSolution

theorem solutionsPreserveGeneric : SolutionsPreserveGeneric (X := X) (Y := Y) := by
  intro Z D J R₀ A₀ hH t _ht g hG s τ hsys
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, hGa, hp, hch, -⟩ := id hH
  haveI : Fact p.Prime := ⟨hp⟩
  haveI : CharP Ω p := charP_of_injective_algebraMap (algebraMap k Ω).injective p
  have hGK : IsGaussTuple (normValuation Ω) K.val a 1 := isGaussTuple_mono (le_sup_left.trans le_sup_left) hGa
  obtain ⟨hi, hg, hu, hb⟩ := hG
  have ga : ∀ i, g (a i) = a i := fun i => by
    rw [hg _ ((le_sup_right : adjoin k (Set.range a) ≤ adjoinTuple K a) (subset_adjoin k _ ⟨i, rfl⟩)),
      (FF t).apply_param_eq]
  have hiS : ∀ z, ‖g.symm z‖ = ‖z‖ := fun z => by rw [← hi, AlgEquiv.apply_symm_apply]
  have hself : ∀ f ∈ K, f ∈ Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.henselizationOver κg (normValuation Ω) (adjoinTuple K a) := fun f hf =>
    mem_henselizationOver ((le_sup_left : K ≤ adjoinTuple K a) hf)
  have hKg : ∀ f ∈ K, g f ∈ Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.henselizationOver κg (normValuation Ω) (adjoinTuple K a) := fun f hf => by
    rw [hg f ((le_sup_left : K ≤ adjoinTuple K a) hf)]
    exact toAlgEquiv_mem_henselizationOver (FF t) (hself f hf)
  have hKgs : ∀ f ∈ K, g.symm f ∈ Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.henselizationOver κg (normValuation Ω) (adjoinTuple K a) := fun f hf => by
    rw [symm_eq_automorphismFamily_symm (FF t) g hi hg f hf]
    exact symm_toAlgEquiv_mem_henselizationOver (FF t) (hself f hf)
  have gsa : ∀ i, g.symm (a i) = a i := fun i => (AlgEquiv.symm_apply_eq _).2 (ga i).symm
  have gsu : g.symm Y.u = Y.u := (AlgEquiv.symm_apply_eq _).2 hu.symm
  have gsb : ∀ i, g.symm (Z.b i) = Z.b i := fun i => (AlgEquiv.symm_apply_eq _).2 (hb i).symm
  have clg := map_mem_closure_adjoinedField Z g hKg ga hu hb
  have clgs := map_mem_closure_adjoinedField Z g.symm hKgs gsa gsu gsb
  have h0 : (0 : Ω) ∈ (FamilyEquivariance.adjoinedField Z : Set Ω) := (FamilyEquivariance.adjoinedField Z).zero_mem
  have hsys' := additiveSystemEval_scaled_eq_zero (X := X) (Y := Y) hp.pos t s τ hsys
  have eσ : ∀ i, g.symm (s i) * Y.u = g.symm (s i * Y.u) := fun i => by rw [map_mul, gsu]
  constructor
  · intro hgs
    have h1 : ChartDynamics.IsGenericParam Z (ChartDynamics.identityPoint Z) (fun i => g.symm (s i)) := by
      have := isGenericParam_map_aut Z g.symm hiS _ s hgs
      rwa [mapByAut_symm_mapByAut] at this
    obtain ⟨hG1, hb1⟩ := isGaussPointRadiusOne_of_isGenericParam Z _ h1
    have hσ : ∀ i, ‖s i * Y.u‖ ≤ 1 := fun i => by
      have := hb1 i
      rwa [eσ, hiS] at this
    have hG1' : IsGaussPointRadiusOne (FamilyEquivariance.adjoinedField Z : Set Ω) (fun i => g.symm (s i * Y.u)) := by
      have e : (fun i => g.symm (s i) * Y.u) = fun i => g.symm (s i * Y.u) := funext eσ
      rw [e] at hG1
      exact hG1
    have hG2 : IsGaussPointRadiusOne (FamilyEquivariance.adjoinedField Z : Set Ω) (fun i => s i * Y.u) := by
      have := isGaussPointRadiusOne_map_isometry h0 (fun i => by rw [hiS]; exact hσ i) hG1' g hi clgs
      simpa using this
    have hθ := norm_le_one_of_additiveSystemEval_add_eq_zero p X.D hp.two_le (scaledSourceCoeffTable X Y t) (scaledTargetCoeffTable X Y t) (norm_scaledSourceCoeffTable_le_one hGK t) (norm_scaledTargetCoeffTable_le_one hGK t)
      (by rw [scaledTargetCoeffTable_leading, Matrix.det_one, norm_one]) _ _ hσ hsys'
    exact isGenericParam_of_isGaussPointRadiusOne Z τ (isGaussPointRadiusOne_target_of_source hGK Z t _ _ hsys' hσ hθ hG2) hθ
  · intro hτ
    obtain ⟨hG1, hθ⟩ := isGaussPointRadiusOne_of_isGenericParam Z τ hτ
    have hσ := norm_le_one_of_additiveSystemEval_add_eq_zero p X.D hp.two_le (scaledTargetCoeffTable X Y t) (scaledSourceCoeffTable X Y t) (norm_scaledTargetCoeffTable_le_one hGK t) (norm_scaledSourceCoeffTable_le_one hGK t)
      (by rw [scaledSourceCoeffTable_leading]; exact norm_det_leadingCoeffMatrix t) _ _ hθ (fun l => by rw [add_comm]; exact hsys' l)
    have hG2 := isGaussPointRadiusOne_source_of_target hGK Z t _ _ hsys' hσ hθ hG1
    have hG3 := isGaussPointRadiusOne_map_isometry h0 hσ hG2 g.symm hiS (fun z hz ε hε => by simpa using clg z hz ε hε)
    have h4 : ChartDynamics.IsGenericParam Z (ChartDynamics.identityPoint Z) (fun i => g.symm (s i)) := by
      refine isGenericParam_of_isGaussPointRadiusOne Z _ ?_ (fun i => by rw [eσ, hiS]; exact hσ i)
      have e : (fun i => g.symm (s i) * Y.u) = fun i => g.symm (s i * Y.u) := funext eσ
      rw [e]
      exact hG3
    have := isGenericParam_map_aut Z g hi _ _ h4
    have e : (fun i => g (g.symm (s i))) = s := funext fun i => by simp
    rwa [e] at this

end Desingularization.LogResolution.PushedBall.StableToricRefinement.FamilyEquivariance.AdditiveSystems
