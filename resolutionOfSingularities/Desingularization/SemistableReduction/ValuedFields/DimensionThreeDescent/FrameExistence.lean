import Desingularization.SemistableReduction.ValuedFields.DimensionThreeDescent.FiltrationInduction
open MvPolynomial

universe u
namespace Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.DefectDescent
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.DimensionThree Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.ReducedBasisExtension

section
variable {M : Type u} [NormedField M] [IsUltrametricDist M] (K1 : Subfield M) {m : ℕ}

theorem exists_frame (Mx Ms hs : Matrix (Fin m) (Fin m) M) (hMt : IsLowerTriangular Mx) (hMd : ∀ a, Mx a a ≠ 0)
    (hF : IsFramedIn K1 (fun a => Mx a a) Ms) (hhs : IsUpperTriangular hs) (hhK : ∀ a l, hs a l ∈ K1)
    (hclose : ∀ a l, ‖(Mx * Ms⁻¹ * hs - 1) a l‖ < 1) :
    ∃ M', IsFramedIn K1 (fun a => Mx a a) M' ∧ LiesWithin M' Mx 1 := by
  obtain ⟨hd, htri, hK⟩ := hF
  have hMsd : ∀ a, Ms a a ≠ 0 := fun a => by rw [hd]; exact hMd a
  have hdMs : Ms.det ≠ 0 := det_ne_zero_of_lowerTriangular htri hMsd
  have hu1 : IsUpperTriangular (Mx * Ms⁻¹) := isUpperTriangular_transform hMt htri (fun a => (hd a).symm) hMsd
  set B := Mx * Ms⁻¹ * hs with hB
  have hBUT : IsUpperTriangular B := upperTriangular_mul hu1 hhs
  have hBle : ∀ a l, ‖B a l‖ ≤ 1 := fun a l => by
    have : B a l = (B - 1) a l + (1 : Matrix (Fin m) (Fin m) M) a l := by simp
    rw [this]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hclose a l).le ?_)
    by_cases h : a = l
    · subst h; simp
    · simp [Matrix.one_apply_ne h]
  have hinvK : MemScalarSet K1.toSubring hs⁻¹ := inv_mem hhs fun a l => hhK a l
  refine ⟨hs⁻¹ * Ms, ⟨fun a => ?_, lowerTriangular_mul (upperTriangular_inv hhs).2 htri, fun a l => ?_⟩, fun a l => ⟨?_, ?_⟩⟩
  · rw [lowerTriangular_mul_diagonal (upperTriangular_inv hhs).2 htri, (upperTriangular_inv hhs).1, one_mul, hd]
  · exact mul_mem hinvK (fun a l => hK a l) a l
  · have : hs⁻¹ * Ms * Mx⁻¹ = B⁻¹ := by
      rw [hB, Matrix.mul_inv_rev, Matrix.mul_inv_rev, Matrix.nonsing_inv_nonsing_inv _
        (isUnit_iff_ne_zero.2 hdMs), Matrix.mul_assoc]
    rw [this]; exact norm_inv_le_one hBUT hBle a l
  · have hu : IsUnit hs.det := by rw [upperTriangular_det hhs]; exact isUnit_one
    have : Mx * (hs⁻¹ * Ms)⁻¹ = B := by
      rw [Matrix.mul_inv_rev, Matrix.nonsing_inv_nonsing_inv _ hu, hB, Matrix.mul_assoc]
    rw [this]; exact hBle a l

end
end Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.DefectDescent
