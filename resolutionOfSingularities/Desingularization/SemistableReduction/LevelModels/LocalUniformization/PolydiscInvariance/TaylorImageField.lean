import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.FrobeniusExpansion
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators NNReal
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.TranslationBallInvariantUnderSmallPolydisc
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls
universe u

section
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] (hWeightedBound : WeightedBoundProperties vk) (η : SeminormPoint vk K) (hR : η.R = ⊤) {σ : Type}
  [Finite σ] (A : AlgClosedValuedExtension hWeightedBound η hR σ)
include hWeightedBound hR

theorem taylorMap_C (f : K) : taylorMap hWeightedBound η hR A (algebraMap (boundedSeries hWeightedBound η hR σ) (BoundedFractionField hWeightedBound η hR σ) (constRingHom (σ := σ) hWeightedBound η hR f)) = C (baseEmbedding hWeightedBound η hR A f) := by
  classical
  rw [taylorMap_algebraMap]
  ext m
  rw [coeff_taylorRingHomBounded, coeff_C]
  have : taylorCoeff hWeightedBound η hR (constRingHom (σ := σ) hWeightedBound η hR f) m = if m = 0 then constRingHom (σ := σ) hWeightedBound η hR f else 0 := by
    apply Subtype.ext
    simp only [taylorCoeff, coe_constRingHom]
    rw [taylorShift_C, coeffInSecond_C]
    split_ifs <;> rfl
  rw [this]
  split_ifs <;> simp [baseEmbedding]

theorem taylorMap_X (i : σ) : taylorMap hWeightedBound η hR A (algebraMap (boundedSeries hWeightedBound η hR σ) (BoundedFractionField hWeightedBound η hR σ) ⟨X i, X_mem_boundedSeries hWeightedBound η hR i⟩) =
    C (variableImage hWeightedBound η hR A i) + X i := by
  classical
  rw [taylorMap_algebraMap]
  ext m
  rw [coeff_taylorRingHomBounded, map_add, coeff_C, coeff_X]
  have : taylorCoeff hWeightedBound η hR ⟨X i, X_mem_boundedSeries hWeightedBound η hR i⟩ m =
      (if m = 0 then ⟨X i, X_mem_boundedSeries hWeightedBound η hR i⟩ else 0) + (if m = Finsupp.single i 1 then 1 else 0) := by
    apply Subtype.ext
    simp only [taylorCoeff]
    rw [taylorShift_X, coeffInSecond_add, coeffInSecond_X_inl, coeffInSecond_X_inr]
    split_ifs <;> simp
  rw [this, RingHom.map_add]
  congr 1
  · split_ifs <;> simp [variableImage]
  · split_ifs <;> simp

noncomputable def toPowerSeriesAlgHom : BoundedFractionField hWeightedBound η hR σ →ₐ[k] MvPowerSeries σ A.Ω :=
  { taylorMap hWeightedBound η hR A with
    commutes' := fun c => by
      have h1 : algebraMap k (BoundedFractionField hWeightedBound η hR σ) c = algebraMap (boundedSeries hWeightedBound η hR σ) (BoundedFractionField hWeightedBound η hR σ) (constRingHom (σ := σ) hWeightedBound η hR (algebraMap k K c)) := by
        rw [IsScalarTower.algebraMap_apply k (boundedSeries hWeightedBound η hR σ) (BoundedFractionField hWeightedBound η hR σ)]
        rfl
      show taylorMap hWeightedBound η hR A (algebraMap k (BoundedFractionField hWeightedBound η hR σ) c) = _
      rw [h1, taylorMap_C, baseEmbedding_algebraMap, MvPowerSeries.algebraMap_apply] }

noncomputable def imageField : IntermediateField k A.Ω := A.ι.fieldRange

noncomputable def equivImageField : BoundedFractionField hWeightedBound η hR σ ≃ₐ[k] imageField hWeightedBound η hR A :=
  AlgEquiv.ofBijective (A.ι.codRestrict (imageField hWeightedBound η hR A).toSubalgebra (fun x => ⟨x, rfl⟩))
    ⟨fun x y h => A.ι.toRingHom.injective (congrArg Subtype.val h),
     fun ⟨z, hz⟩ => by obtain ⟨x, rfl⟩ := hz; exact ⟨x, rfl⟩⟩

theorem equivImageField_symm_apply (x : BoundedFractionField hWeightedBound η hR σ) : (equivImageField hWeightedBound η hR A).symm ⟨A.ι x, x, rfl⟩ = x := by
  rw [AlgEquiv.symm_apply_eq]; rfl

theorem boundedToAmbient_mem_imageField (F : boundedSeries hWeightedBound η hR σ) : boundedToAmbient hWeightedBound η hR A F ∈ imageField hWeightedBound η hR A := ⟨_, rfl⟩

end
end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.TranslationBallInvariantUnderSmallPolydisc
