import Desingularization.WeightedSupNorm.FractionRingAbsoluteValue

universe u
namespace Desingularization.PowerSeriesHomomorphisms.GaussNormExtension
open TensorProduct

structure IsTrivialNormWithResidueField (κ M : Type u) [Field κ] [NormedField M] [Algebra κ M] : Prop where
  triv : ∀ c : κ, c ≠ 0 → ‖algebraMap κ M c‖₊ = 1
  res : ∀ y : M, ‖y‖₊ ≤ 1 → ∃ c : κ, ‖y - algebraMap κ M c‖₊ < 1

variable {κ M : Type u} [Field κ] [NormedField M] [IsUltrametricDist M] [Algebra κ M]

variable (κ) in
noncomputable def vectorSpaceBasis (A : Type u) [Field A] [Algebra κ A] :
    Module.Basis (Module.Basis.ofVectorSpaceIndex κ A) κ A := Module.Basis.ofVectorSpace κ A

theorem isDomain_tensorProduct (hR : IsTrivialNormWithResidueField κ M) (A : Type u) [Field A] [Algebra κ A] : IsDomain (M ⊗[κ] A) := by
  have h1 : gaussNorm (vectorSpaceBasis κ A) (1 : M ⊗[κ] A) = 1 := by
    rw [Algebra.TensorProduct.one_def]; exact gaussNorm_one_tmul_of_ne_zero _ hR.triv one_ne_zero
  have : Nontrivial (M ⊗[κ] A) := ⟨⟨1, 0, fun h => by rw [h, gaussNorm_zero] at h1; exact zero_ne_one h1⟩⟩
  have : NoZeroDivisors (M ⊗[κ] A) := ⟨fun {x y} hxy => by
    have := congrArg (gaussNorm (vectorSpaceBasis κ A)) hxy
    rw [gaussNorm_mul _ hR.triv hR.res, gaussNorm_zero, mul_eq_zero] at this
    exact this.imp (gaussNorm_eq_zero _).mp (gaussNorm_eq_zero _).mp⟩
  exact NoZeroDivisors.to_isDomain _

section
variable {A : Type u} [Field A] [Algebra κ A] [IsDomain (M ⊗[κ] A)] (hR : IsTrivialNormWithResidueField κ M)

variable (A) in
noncomputable def gaussAbsoluteValue : AbsoluteValue (FractionRing (M ⊗[κ] A)) ℝ :=
  fractionRingAbsoluteValue (g := gaussNorm (vectorSpaceBasis κ A)) (gaussNorm_mul _ hR.triv hR.res) (fun _ => gaussNorm_eq_zero _) (gaussNorm_add_le_max _)

variable (A) in
abbrev GaussField := WithAbs (gaussAbsoluteValue A hR)

noncomputable def tensorToGaussField : M ⊗[κ] A →+* GaussField A hR :=
  (WithAbs.equiv (gaussAbsoluteValue A hR)).symm.toRingHom.comp (algebraMap _ (FractionRing (M ⊗[κ] A)))

theorem norm_tensorToGaussField (t : M ⊗[κ] A) : ‖tensorToGaussField hR t‖ = gaussNorm (vectorSpaceBasis κ A) t := by
  show (fractionRingValue (gaussNorm (vectorSpaceBasis κ A)) (algebraMap _ (FractionRing (M ⊗[κ] A)) t) : ℝ) = _
  rw [fractionRingValue_algebraMap (gaussNorm_mul _ hR.triv hR.res) (fun _ => gaussNorm_eq_zero _)]

theorem norm_gaussField (x : GaussField A hR) : ‖x‖ = fractionRingValue (gaussNorm (vectorSpaceBasis κ A)) x.ofAbs := rfl

instance instIsUltrametricDistGaussField : IsUltrametricDist (GaussField A hR) :=
  IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm fun x y => by
    simp only [norm_gaussField, WithAbs.ofAbs_add]
    exact_mod_cast fractionRingValue_add_le_max (gaussNorm_mul _ hR.triv hR.res) (fun _ => gaussNorm_eq_zero _) (gaussNorm_add_le_max _) _ _

noncomputable def leftToGaussField : M →+* GaussField A hR := (tensorToGaussField hR).comp Algebra.TensorProduct.includeLeftRingHom

noncomputable def rightToGaussField : A →+* GaussField A hR := (tensorToGaussField hR).comp Algebra.TensorProduct.includeRight.toRingHom

theorem leftToGaussField_mul_rightToGaussField (m : M) (a : A) : leftToGaussField hR m * rightToGaussField hR a = tensorToGaussField hR (m ⊗ₜ[κ] a) := by
  simp [leftToGaussField, rightToGaussField, ← map_mul, Algebra.TensorProduct.tmul_mul_tmul]

theorem norm_leftToGaussField (m : M) : ‖leftToGaussField (A := A) hR m‖ = ‖m‖ := by
  have h : leftToGaussField (A := A) hR m = tensorToGaussField hR (m • (1 : M ⊗[κ] A)) := by
    simp [leftToGaussField, Algebra.TensorProduct.one_def, TensorProduct.smul_tmul']
  rw [h, norm_tensorToGaussField, gaussNorm_smul, Algebra.TensorProduct.one_def, gaussNorm_one_tmul_of_ne_zero _ hR.triv one_ne_zero, mul_one]
  rfl

theorem norm_rightToGaussField_of_ne_zero {a : A} (ha : a ≠ 0) : ‖rightToGaussField hR a‖ = 1 := by
  show ‖tensorToGaussField hR ((1 : M) ⊗ₜ[κ] a)‖ = 1
  rw [norm_tensorToGaussField, gaussNorm_one_tmul_of_ne_zero _ hR.triv ha]; rfl

theorem norm_rightToGaussField_le (a : A) : ‖rightToGaussField hR a‖ ≤ 1 := by
  by_cases ha : a = 0
  · simp [ha]
  · rw [norm_rightToGaussField_of_ne_zero hR ha]

theorem norm_le_norm_sum_of_linearIndependent {β : Type*} [Fintype β] (f : β → A) (hf : LinearIndependent κ f) (m : β → M) (j : β) :
    ‖m j‖ ≤ ‖∑ j, leftToGaussField hR (m j) * rightToGaussField hR (f j)‖ := by
  simp only [leftToGaussField_mul_rightToGaussField, ← map_sum, norm_tensorToGaussField]
  exact_mod_cast nnnorm_le_gaussNorm_sum_tmul _ hR.triv hR.res f hf m j

end
end Desingularization.PowerSeriesHomomorphisms.GaussNormExtension
