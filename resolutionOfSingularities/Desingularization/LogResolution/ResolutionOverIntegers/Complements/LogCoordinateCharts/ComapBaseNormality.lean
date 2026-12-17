import Desingularization.LogResolution.ResolutionOverIntegers.Complements.LogCoordinateCharts.EvalAtTNonUnits
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.ResidueKernelLocalization
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Polynomial Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.PolynomialSubalgebraResidue
universe u

section
variable {Λ : Type u} [CommRing Λ] {K K' L L₁ : Type u} [Field K] [Field K'] [Algebra Λ K] [Algebra Λ K']
  [Algebra K K'] [IsScalarTower Λ K K'] [Field L] [Field L₁] [Algebra Λ L] [Algebra Λ L₁] [Algebra L L₁]
  [IsScalarTower Λ L L₁] (η : Subalgebra Λ K) (T : K') (ρ : η →ₐ[Λ] L) (T₁ : L₁) (hT : Transcendental K T)

theorem isNormal_comapBase {R' : Subalgebra Λ K'} (hN : IsNormal R') : IsNormal (comapBase (K := K) R') := by
  intro x hx
  show algebraMap K K' x ∈ R'
  apply hN
  let φ : comapBase (K := K) R' →+* R' :=
    { toFun := fun c => ⟨algebraMap K K' c, c.2⟩
      map_one' := by ext; simp
      map_mul' := by intro a b; ext; simp
      map_zero' := by ext; simp
      map_add' := by intro a b; ext; simp }
  exact IsIntegral.map_of_comp_eq φ (algebraMap K K') (by ext; rfl) hx

theorem isUnitIn_of_isUnitIn_algebraMap_mul_pow {R' : Subalgebra Λ K'} (hN : IsNormal R') {r : ℕ} (hr : 0 < r) {c : K}
    (hc : IsUnitIn (comapBase (K := K) R') c) (hu : IsUnitIn R' (algebraMap K K' c * T ^ r)) : IsUnitIn R' T := by
  have hT0 : T ≠ 0 := fun h => by
    have := hu.2.1; rw [h, zero_pow hr.ne', mul_zero] at this; exact this rfl
  have hc0 : algebraMap K K' c ≠ 0 := (_root_.map_ne_zero _).2 hc.2.1
  have hci : algebraMap K K' c⁻¹ ∈ R' := hc.2.2
  have hcm : algebraMap K K' c ∈ R' := hc.1
  have hTr : T ^ r ∈ R' := by
    have : T ^ r = (algebraMap K K' c * T ^ r) * algebraMap K K' c⁻¹ := by
      rw [map_inv₀]; field_simp
    rw [this]; exact mul_mem hu.1 hci
  have hTri : (T⁻¹) ^ r ∈ R' := by
    have : (T⁻¹) ^ r = (algebraMap K K' c * T ^ r)⁻¹ * algebraMap K K' c := by
      rw [inv_pow]; field_simp
    rw [this]; exact mul_mem hu.2.2 hcm
  refine ⟨hN T (IsIntegral.of_pow hr ?_), hT0, hN _ (IsIntegral.of_pow hr ?_)⟩
  · exact isIntegral_algebraMap (R := R') (A := K') (x := ⟨T ^ r, hTr⟩)
  · exact isIntegral_algebraMap (R := R') (A := K') (x := ⟨(T⁻¹) ^ r, hTri⟩)

end
end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.ResidueKernelLocalization
