import Desingularization.SemistableReduction.ValuedFields.DimensionThreeDescent.ExtendedValuation
universe u
namespace Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.EndomorphismAlgebraicity
open TensorProduct

structure ResidueData (κ M : Type u) [Field κ] [NormedField M] [Algebra κ M] : Prop where
  triv : ∀ c : κ, c ≠ 0 → ‖algebraMap κ M c‖₊ = 1
  res : ∀ y : M, ‖y‖₊ ≤ 1 → ∃ c : κ, ‖y - algebraMap κ M c‖₊ < 1

variable {κ M : Type u} [Field κ] [NormedField M] [IsUltrametricDist M] [Algebra κ M]

variable (κ) in
noncomputable def algebraicBound (A : Type u) [Field A] [Algebra κ A] :
    Module.Basis (Module.Basis.ofVectorSpaceIndex κ A) κ A := Module.Basis.ofVectorSpace κ A

theorem isDomain_tensorProduct (hR : ResidueData κ M) (A : Type u) [Field A] [Algebra κ A] : IsDomain (M ⊗[κ] A) := by
  have h1 : denominatorNorm (algebraicBound κ A) (1 : M ⊗[κ] A) = 1 := by
    rw [Algebra.TensorProduct.one_def]
    exact tensorNorm_one_tmul _ hR.triv one_ne_zero
  have : Nontrivial (M ⊗[κ] A) :=
    ⟨⟨1, 0, fun h => by
      rw [h, tensorNorm_zero] at h1
      exact zero_ne_one h1⟩⟩
  have : NoZeroDivisors (M ⊗[κ] A) := ⟨fun {x y} hxy => by
    have := congrArg (denominatorNorm (algebraicBound κ A)) hxy
    rw [tensorNorm_mul _ hR.triv hR.res, tensorNorm_zero, mul_eq_zero] at this
    exact this.imp (tensorNorm_eq_zero _).mp (tensorNorm_eq_zero _).mp⟩
  exact NoZeroDivisors.to_isDomain _

section
variable {A : Type u} [Field A] [Algebra κ A] [IsDomain (M ⊗[κ] A)] (hR : ResidueData κ M)

variable (A) in
noncomputable def denominatorAbsValue : AbsoluteValue (FractionRing (M ⊗[κ] A)) ℝ :=
  numeratorAbsValue (g := denominatorNorm (algebraicBound κ A)) (tensorNorm_mul _ hR.triv hR.res) (fun _ => tensorNorm_eq_zero _) (tensorNorm_add _)

variable (A) in
abbrev galoisField := WithAbs (denominatorAbsValue A hR)

noncomputable def tensorInclusion : M ⊗[κ] A →+* galoisField A hR :=
  (WithAbs.equiv (denominatorAbsValue A hR)).symm.toRingHom.comp (algebraMap _ (FractionRing (M ⊗[κ] A)))

theorem norm_tensorEmbedding (t : M ⊗[κ] A) : ‖tensorInclusion hR t‖ = denominatorNorm (algebraicBound κ A) t := by
  show (numeratorValuation (denominatorNorm (algebraicBound κ A)) (algebraMap _ (FractionRing (M ⊗[κ] A)) t) : ℝ) = _
  rw [extendedValuation_algebraMap (tensorNorm_mul _ hR.triv hR.res) (fun _ => tensorNorm_eq_zero _)]

theorem norm_finiteField (x : galoisField A hR) : ‖x‖ = numeratorValuation (denominatorNorm (algebraicBound κ A)) x.ofAbs := rfl

instance instIsUltrametricDistGaloisField : IsUltrametricDist (galoisField A hR) :=
  IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm fun x y => by
    simp only [norm_finiteField, WithAbs.ofAbs_add]
    exact_mod_cast extendedValuation_add (tensorNorm_mul _ hR.triv hR.res) (fun _ => tensorNorm_eq_zero _) (tensorNorm_add _) _ _

noncomputable def moduleInclusion : M →+* galoisField A hR := (tensorInclusion hR).comp Algebra.TensorProduct.includeLeftRingHom

noncomputable def algebraInclusion : A →+* galoisField A hR := (tensorInclusion hR).comp Algebra.TensorProduct.includeRight.toRingHom

theorem matrixEmbedding_mul_baseEmbedding (m : M) (a : A) : moduleInclusion hR m * algebraInclusion hR a = tensorInclusion hR (m ⊗ₜ[κ] a) := by
  simp [moduleInclusion, algebraInclusion, ← map_mul, Algebra.TensorProduct.tmul_mul_tmul]

theorem norm_matrixEmbedding (m : M) : ‖moduleInclusion (A := A) hR m‖ = ‖m‖ := by
  have h : moduleInclusion (A := A) hR m = tensorInclusion hR (m • (1 : M ⊗[κ] A)) := by
    simp [moduleInclusion, Algebra.TensorProduct.one_def, TensorProduct.smul_tmul']
  rw [h, norm_tensorEmbedding, tensorNorm_smul, Algebra.TensorProduct.one_def, tensorNorm_one_tmul _ hR.triv one_ne_zero,
    mul_one]
  rfl

theorem norm_baseEmbedding {a : A} (ha : a ≠ 0) : ‖algebraInclusion hR a‖ = 1 := by
  show ‖tensorInclusion hR ((1 : M) ⊗ₜ[κ] a)‖ = 1
  rw [norm_tensorEmbedding, tensorNorm_one_tmul _ hR.triv ha]
  rfl

theorem norm_baseEmbedding_le (a : A) : ‖algebraInclusion hR a‖ ≤ 1 := by
  by_cases ha : a = 0
  · simp [ha]
  · rw [norm_baseEmbedding hR ha]

theorem isOrthogonal {β : Type*} [Fintype β] (f : β → A) (hf : LinearIndependent κ f) (m : β → M) (j : β) :
    ‖m j‖ ≤ ‖∑ j, moduleInclusion hR (m j) * algebraInclusion hR (f j)‖ := by
  simp only [matrixEmbedding_mul_baseEmbedding, ← map_sum, norm_tensorEmbedding]
  exact_mod_cast tensorNorm_of_linearIndependent _ hR.triv hR.res f hf m j

end
end Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.EndomorphismAlgebraicity
