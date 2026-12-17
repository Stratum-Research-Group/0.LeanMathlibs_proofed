import Desingularization.SemistableReduction.PolydiscInvariance.FrobeniusInjectivity
open scoped BigOperators NNReal
open MvPowerSeries
namespace Desingularization.SemistableReduction.CubeTranslations.SmallFiberBallsInvariant
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.CubeTranslations
universe u

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K] (hWeightedBoundProperties : WeightedBoundProperties k) (η : Desingularization.LogRegularModels.SeminormPoint k K) (hR : η.R = ⊤) {σ : Type}
  [Finite σ] (A : AlgClosedValuedExtension hWeightedBoundProperties η hR σ)
include hWeightedBoundProperties hR

theorem taylorMap_C (f : K) : taylorMap hWeightedBoundProperties η hR A (algebraMap (boundedSeries hWeightedBoundProperties η hR σ) (BoundedFractionField hWeightedBoundProperties η hR σ) (constBounded (σ := σ) hWeightedBoundProperties η hR f)) = C (baseFieldEmbedding hWeightedBoundProperties η hR A f) := by
  classical
  rw [taylorMap_algebraMap]
  ext m
  rw [coeff_taylorShiftRingHom, coeff_C]
  have hm : taylorCoeffBounded hWeightedBoundProperties η hR (constBounded (σ := σ) hWeightedBoundProperties η hR f) m = if m = 0 then constBounded (σ := σ) hWeightedBoundProperties η hR f else 0 := by
    apply Subtype.ext
    simp only [taylorCoeffBounded, coe_constBounded]
    rw [taylorShift_C, coeffInSecondBlock_C]
    split_ifs <;> rfl
  rw [hm]
  split_ifs <;> simp [baseFieldEmbedding]

theorem taylorMap_X (i : σ) : taylorMap hWeightedBoundProperties η hR A (algebraMap (boundedSeries hWeightedBoundProperties η hR σ) (BoundedFractionField hWeightedBoundProperties η hR σ) ⟨X i, X_mem_boundedSeries hWeightedBoundProperties η hR i⟩) =
    C (variableImage hWeightedBoundProperties η hR A i) + X i := by
  classical
  rw [taylorMap_algebraMap]
  ext m
  rw [coeff_taylorShiftRingHom, map_add, coeff_C, coeff_X]
  have hm : taylorCoeffBounded hWeightedBoundProperties η hR ⟨X i, X_mem_boundedSeries hWeightedBoundProperties η hR i⟩ m =
      (if m = 0 then ⟨X i, X_mem_boundedSeries hWeightedBoundProperties η hR i⟩ else 0) + (if m = Finsupp.single i 1 then 1 else 0) := by
    apply Subtype.ext
    simp only [taylorCoeffBounded]
    rw [taylorShift_X, coeffInSecondBlock_add, coeffInSecondBlock_X_inl, coeffInSecondBlock_X_inr]
    split_ifs <;> simp
  rw [hm, map_add]
  congr 1
  · split_ifs <;> simp [variableImage]
  · split_ifs <;> simp

noncomputable def taylorMapAlgHom : BoundedFractionField hWeightedBoundProperties η hR σ →ₐ[k] MvPowerSeries σ A.Ω :=
  { taylorMap hWeightedBoundProperties η hR A with
    commutes' := fun c => by
      have h1 : algebraMap k (BoundedFractionField hWeightedBoundProperties η hR σ) c = algebraMap (boundedSeries hWeightedBoundProperties η hR σ) (BoundedFractionField hWeightedBoundProperties η hR σ) (constBounded (σ := σ) hWeightedBoundProperties η hR (algebraMap k K c)) := by
        rw [IsScalarTower.algebraMap_apply k (boundedSeries hWeightedBoundProperties η hR σ) (BoundedFractionField hWeightedBoundProperties η hR σ)]
        congr 1
        apply Subtype.ext
        rw [coe_constBounded, Subalgebra.coe_algebraMap, MvPowerSeries.algebraMap_apply]
      show taylorMap hWeightedBoundProperties η hR A (algebraMap k (BoundedFractionField hWeightedBoundProperties η hR σ) c) = _
      rw [h1, taylorMap_C, baseFieldEmbedding_algebraMap, MvPowerSeries.algebraMap_apply] }

theorem taylorMapAlgHom_apply (x : BoundedFractionField hWeightedBoundProperties η hR σ) : taylorMapAlgHom hWeightedBoundProperties η hR A x = taylorMap hWeightedBoundProperties η hR A x := rfl

noncomputable def fractionFieldImage : IntermediateField k A.Ω := A.ι.fieldRange

noncomputable def fractionFieldEquivImage : BoundedFractionField hWeightedBoundProperties η hR σ ≃ₐ[k] fractionFieldImage hWeightedBoundProperties η hR A :=
  AlgEquiv.ofBijective (A.ι.codRestrict (fractionFieldImage hWeightedBoundProperties η hR A).toSubalgebra (fun x => ⟨x, rfl⟩))
    ⟨fun x y h => A.ι.toRingHom.injective (congrArg Subtype.val h),
     fun ⟨z, hz⟩ => by obtain ⟨x, rfl⟩ := hz; exact ⟨x, rfl⟩⟩

theorem fractionFieldEquivImage_apply (x : BoundedFractionField hWeightedBoundProperties η hR σ) : ((fractionFieldEquivImage hWeightedBoundProperties η hR A x : fractionFieldImage hWeightedBoundProperties η hR A) : A.Ω) = A.ι x := rfl

theorem fractionFieldEquivImage_symm_apply (x : BoundedFractionField hWeightedBoundProperties η hR σ) : (fractionFieldEquivImage hWeightedBoundProperties η hR A).symm ⟨A.ι x, x, rfl⟩ = x := by
  rw [AlgEquiv.symm_apply_eq]; rfl

theorem boundedToExtension_mem_fractionFieldImage (F : boundedSeries hWeightedBoundProperties η hR σ) : boundedToExtension hWeightedBoundProperties η hR A F ∈ fractionFieldImage hWeightedBoundProperties η hR A := ⟨_, rfl⟩

end
end Desingularization.SemistableReduction.CubeTranslations.SmallFiberBallsInvariant
