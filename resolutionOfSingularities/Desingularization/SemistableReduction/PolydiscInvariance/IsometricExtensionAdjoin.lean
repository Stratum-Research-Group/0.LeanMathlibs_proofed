import Desingularization.SemistableReduction.PolydiscInvariance.GaussTupleEvaluationBounds
open MvPowerSeries
namespace Desingularization.SemistableReduction.CubeTranslations.GaussNormIsometries
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.LocalMonomialization Desingularization.SemistableReduction.FormalFlows Desingularization.HenselianFunctions
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω]
  [Algebra k Ω]

open scoped IntermediateField.algebraAdjoinAdjoin in
theorem exists_isometric_extension_adjoin (R : Subalgebra k Ω) (φ : R →ₐ[k] Ω) (hφ : ∀ x, ‖φ x‖ = ‖(x : Ω)‖) :
    ∃ σ' : IntermediateField.adjoin k (R : Set Ω) →ₐ[k] Ω, (∀ z, ‖σ' z‖ = ‖(z : Ω)‖) ∧
      ∀ x (hx : x ∈ R), σ' ⟨x, IntermediateField.subset_adjoin k _ hx⟩ = φ ⟨x, hx⟩ := by
  classical
  have hRs : Algebra.adjoin k (R : Set Ω) = R := Algebra.adjoin_eq R
  let φ' : Algebra.adjoin k (R : Set Ω) →ₐ[k] Ω := φ.comp (Subalgebra.equivOfEq _ _ hRs).toAlgHom
  have hφ' : ∀ x, ‖φ' x‖ = ‖(x : Ω)‖ := fun x => hφ _
  have hinj : Function.Injective φ' := by
    refine (injective_iff_map_eq_zero φ').2 fun x hx => Subtype.ext ?_
    have h := hφ' x
    rw [hx, norm_zero] at h
    exact norm_eq_zero.1 h.symm
  refine ⟨IsFractionRing.liftAlgHom (K := IntermediateField.adjoin k (R : Set Ω)) hinj, fun z => ?_,
    fun x hx => ?_⟩
  · obtain ⟨x, y, hy, rfl⟩ := IsFractionRing.div_surjective (A := Algebra.adjoin k (R : Set Ω)) z
    rw [map_div₀, IsFractionRing.liftAlgHom_apply, IsFractionRing.liftAlgHom_apply,
      IsFractionRing.lift_algebraMap, IsFractionRing.lift_algebraMap, norm_div]
    rw [IntermediateField.coe_div, norm_div]
    exact congrArg₂ (· / ·) (hφ' x) (hφ' y)
  · have e : (⟨x, IntermediateField.subset_adjoin k _ hx⟩ : IntermediateField.adjoin k (R : Set Ω)) =
        algebraMap (Algebra.adjoin k (R : Set Ω)) _ ⟨x, Algebra.subset_adjoin hx⟩ := rfl
    rw [e, IsFractionRing.liftAlgHom_apply, IsFractionRing.lift_algebraMap]
    rfl

end Desingularization.SemistableReduction.CubeTranslations.GaussNormIsometries
