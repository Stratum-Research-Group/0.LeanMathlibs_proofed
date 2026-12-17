import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.GaussTupleNormOfEval
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.FractionIntermediateField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.IsometricAutomorphisms
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
universe u
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω]
  [Algebra k Ω]

open scoped IntermediateField.algebraAdjoinAdjoin in
theorem exists_isometric_algHom_adjoin_extending (R : Subalgebra vk.integer Ω) (φ : R →ₐ[vk.integer] Ω) (hφ : ∀ x, ‖φ x‖ = ‖(x : Ω)‖) :
    ∃ σ' : IntermediateField.adjoin k (R : Set Ω) →ₐ[k] Ω, (∀ z, ‖σ' z‖ = ‖(z : Ω)‖) ∧
      ∀ x (hx : x ∈ R), σ' ⟨x, IntermediateField.subset_adjoin k _ hx⟩ = φ ⟨x, hx⟩ := by
  classical
  let inc : R →+* IntermediateField.adjoin k (R : Set Ω) :=
    { toFun := fun x => ⟨x, IntermediateField.subset_adjoin k _ x.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  letI : Algebra R (IntermediateField.adjoin k (R : Set Ω)) := inc.toAlgebra
  have hinc : ∀ x : R, ((algebraMap R (IntermediateField.adjoin k (R : Set Ω)) x :
      IntermediateField.adjoin k (R : Set Ω)) : Ω) = x := fun _ => rfl
  haveI : FaithfulSMul R (IntermediateField.adjoin k (R : Set Ω)) :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 fun x y h => Subtype.ext (by rw [← hinc x, ← hinc y, h])
  haveI : IsFractionRing R (IntermediateField.adjoin k (R : Set Ω)) :=
    IsFractionRing.of_field (R := R) (K := IntermediateField.adjoin k (R : Set Ω)) fun z => by
      have hz : (z : Ω) ∈ Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.fractionIntermediateField R :=
        (IntermediateField.adjoin_le_iff (T := Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.fractionIntermediateField R)).2
          (fun x hx => Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.mem_fractionIntermediateField_iff.2 ⟨x, hx, 1, R.one_mem, one_ne_zero, (div_one x).symm⟩) z.2
      obtain ⟨a, ha, b, hb, -, e⟩ := hz
      exact ⟨⟨a, ha⟩, ⟨b, hb⟩, Subtype.ext (by rw [IntermediateField.coe_div]; exact e)⟩
  have hinj : Function.Injective (φ : R →+* Ω) := by
    refine (injective_iff_map_eq_zero (φ : R →+* Ω)).2 fun x hx => Subtype.ext ?_
    have h1 := hφ x
    rw [show φ x = 0 from hx, norm_zero] at h1
    exact norm_eq_zero.1 h1.symm
  have hσ0 : ∀ x : R, IsFractionRing.lift hinj (algebraMap R (IntermediateField.adjoin k (R : Set Ω)) x) = φ x :=
    fun x => IsFractionRing.lift_algebraMap hinj x
  have hcomm : ∀ c : k, IsFractionRing.lift hinj (algebraMap k (IntermediateField.adjoin k (R : Set Ω)) c) =
      algebraMap k Ω c := by
    intro c
    obtain ⟨n, hn, dd, hd, hd0, e⟩ := Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.exists_mul_algebraMap_eq (⊥ : Subalgebra vk.integer Ω) c
    obtain ⟨a, rfl⟩ := Algebra.mem_bot.1 hn
    obtain ⟨b, rfl⟩ := Algebra.mem_bot.1 hd
    have e' : algebraMap R (IntermediateField.adjoin k (R : Set Ω)) (algebraMap vk.integer R b) *
        algebraMap k (IntermediateField.adjoin k (R : Set Ω)) c =
        algebraMap R (IntermediateField.adjoin k (R : Set Ω)) (algebraMap vk.integer R a) := Subtype.ext e
    have h1 := congrArg (IsFractionRing.lift hinj) e'
    rw [map_mul, hσ0, hσ0, AlgHom.commutes, AlgHom.commutes, ← e] at h1
    exact mul_left_cancel₀ hd0 h1
  refine ⟨{ IsFractionRing.lift hinj with commutes' := hcomm }, fun z => ?_, fun x hx => hσ0 ⟨x, hx⟩⟩
  obtain ⟨x, y, hy, rfl⟩ := IsFractionRing.div_surjective (A := R) z
  show ‖IsFractionRing.lift hinj _‖ = _
  rw [map_div₀, hσ0, hσ0, norm_div, IntermediateField.coe_div, norm_div, hφ, hφ, hinc, hinc]

end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.IsometricAutomorphisms
