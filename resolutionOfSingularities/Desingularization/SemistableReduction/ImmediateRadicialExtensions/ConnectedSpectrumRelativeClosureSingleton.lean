import Desingularization.SemistableReduction.ImmediateRadicialExtensions.CompleteAlgClosedBaseImmediate
open scoped NNReal TensorProduct

universe u
namespace Desingularization.SemistableReduction.AlgClosedValuedFields.ConnectedSpectrumTower
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis

section
variable {M : Type u} [NormedField M] [IsUltrametricDist M] [CompleteSpace M] [IsAlgClosed M]

omit [CompleteSpace M] [IsAlgClosed M] in
theorem isConnectedTensorSpectrum_relativeAlgebraicClosure_singleton {p : ℕ} (hOne : ConnAtOfSimpleAlgebraic.{u} p) (hMax : ExistsMaximalImmediateExtension.{u}) (hAm : Desingularization.NonarchimedeanAnalysis.AmalgamationProperty.{u})
    (hCl : Desingularization.NonarchimedeanAnalysis.IsAlgClosedClosure.{u}) (hAmb : Desingularization.NonarchimedeanAnalysis.ExistsIsometricCompleteAlgClosed.{u}) {C : Type u} [NormedField C] [NormedAlgebra C M]
    (hC : IsCompleteAlgClosedBase p C) (a : M) : IsConnectedTensorSpectrum C (relativeAlgebraicClosure C M {a}) := by
  have := hC.um
  obtain ⟨Ĉ, _, _, _, hsph, himm⟩ := hMax C
  have hB : IsCompleteAlgClosedBase p Ĉ := isCompleteAlgClosedBase_of_isImmediate_of_sphericallyComplete hAmb hC hsph himm
  have : CompleteSpace Ĉ := hB.cpl
  have : IsAlgClosed Ĉ := hB.ac
  have hCĈ : IsConnectedTensorSpectrum C Ĉ := isConnectedTensorSpectrum_of_isImmediate hOne hAm hCl (M := Ĉ) hC himm
  obtain ⟨S, _, _, _, _, f₁, f₂, h₁, h₂, hc⟩ := hAm C Ĉ M (algebraMap C Ĉ) (algebraMap C M)
    (fun x => ⟨norm_algebraMap' _ _, norm_algebraMap' _ _⟩)
  letI nĈS : NormedAlgebra Ĉ S :=
    { f₁.toAlgebra with
      norm_smul_le := fun c s => by
        show ‖f₁ c * s‖ ≤ ‖c‖ * ‖s‖
        rw [norm_mul, h₁] }
  letI nCS : NormedAlgebra C S :=
    { (f₁.comp (algebraMap C Ĉ)).toAlgebra with
      norm_smul_le := fun c s => by
        show ‖f₁ (algebraMap C Ĉ c) * s‖ ≤ ‖c‖ * ‖s‖
        rw [norm_mul, h₁, norm_algebraMap'] }
  haveI : IsScalarTower C Ĉ S := IsScalarTower.of_algebraMap_eq fun c => rfl
  let f₂' : M →ₐ[C] S :=
    { f₂ with
      commutes' := fun c => by
        show f₂ (algebraMap C M c) = f₁ (algebraMap C Ĉ c)
        exact (RingHom.congr_fun hc c).symm }
  have hE := isConnectedTensorSpectrum_of_sphericallyComplete (C := C) hOne hCĈ hB hsph (f₂' a)
  letI := normedAlgebraIntermediateFieldOfScalarTower (C := C) (relativeAlgebraicClosure Ĉ S {f₂' a})
  let g : relativeAlgebraicClosure C M {a} →ₐ[C] relativeAlgebraicClosure Ĉ S {f₂' a} :=
    { toFun := fun x => ⟨f₂' x, map_mem_relativeAlgebraicClosure_singleton f₂' h₂ a x.2⟩
      map_one' := Subtype.ext (map_one f₂')
      map_mul' := fun x y => Subtype.ext (map_mul f₂' (x : M) y)
      map_zero' := Subtype.ext (map_zero f₂')
      map_add' := fun x y => Subtype.ext (map_add f₂' (x : M) y)
      commutes' := fun c => Subtype.ext (by
        rw [IsScalarTower.algebraMap_apply C Ĉ (relativeAlgebraicClosure Ĉ S {f₂' a})]
        exact f₂'.commutes c) }
  exact isConnected_tensorSpectrum_of_isometry hAm g (fun x => h₂ x) hE

end
end Desingularization.SemistableReduction.AlgClosedValuedFields.ConnectedSpectrumTower
