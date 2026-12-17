import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.SphericalPushforward
open scoped NNReal TensorProduct

universe u
namespace Desingularization.SemistableReduction.RegularModels.AdditiveCurves.TowerConnectedness
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves

section
variable {M : Type u} [NormedField M] [IsUltrametricDist M] [CompleteSpace M] [IsAlgClosed M]

omit [CompleteSpace M] [IsAlgClosed M] in
theorem isGenerated_one {p : ℕ} (hOne : IsOneMinusConnected.{u} p) (hMax : MaximalImmediate.{u}) (hAm : amalgamation.{u})
    (hCl : algebraicClosure.{u}) (hAmb : ambientAlgebraicClosure.{u}) {C : Type u} [NormedField C] [NormedAlgebra C M]
    (hC : BaseData p C) (a : M) : IsConnectedAt C (analyticRing C M {a}) := by
  have := hC.um
  obtain ⟨Ĉ, _, _, _, hsph, himm⟩ := hMax C
  have hB : BaseData p Ĉ := max_base hAmb hC hsph himm
  have : CompleteSpace Ĉ := hB.cpl
  have : IsAlgClosed Ĉ := hB.ac
  have hCĈ : IsConnectedAt C Ĉ := isConnectedAt_of_immediate hOne hAm hCl (M := Ĉ) hC himm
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
  have hE := isSpherical_succ (C := C) hOne hCĈ hB hsph (f₂' a)
  letI := normedAlgebraEquiv (C := C) (analyticRing Ĉ S {f₂' a})
  let g : analyticRing C M {a} →ₐ[C] analyticRing Ĉ S {f₂' a} :=
    { toFun := fun x => ⟨f₂' x, mem_pushforward f₂' h₂ a x.2⟩
      map_one' := Subtype.ext (map_one f₂')
      map_mul' := fun x y => Subtype.ext (map_mul f₂' (x : M) y)
      map_zero' := Subtype.ext (map_zero f₂')
      map_add' := fun x y => Subtype.ext (map_add f₂' (x : M) y)
      commutes' := fun c => Subtype.ext (by
        rw [IsScalarTower.algebraMap_apply C Ĉ (analyticRing Ĉ S {f₂' a})]
        exact f₂'.commutes c) }
  exact isConnectedAt_of_le hAm g (fun x => h₂ x) hE

end
end Desingularization.SemistableReduction.RegularModels.AdditiveCurves.TowerConnectedness
