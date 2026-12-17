import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelProperties
import Desingularization.SemistableReduction.LogChartAlgebra.LocalizationAndDomination
namespace Desingularization.SemistableReduction.SchemeModels
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses
universe u

namespace NormalizedBlowupEqNormalizationBlowup
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem isIntegral_of_le {A B : Subalgebra k K} (h : A ≤ B) {x : K} (hx : IsIntegral A x) : IsIntegral B x := by
  let _ : Algebra A B := (Subalgebra.inclusion h).toRingHom.toAlgebra
  have : IsScalarTower A B K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  exact hx.tower_top

theorem le_normalize (A : Subalgebra k K) : A ≤ Desingularization.LogRegularModels.normalization A := fun y hy =>
  mem_normalization_iff.2 (isIntegral_algebraMap (R := A) (x := (⟨y, hy⟩ : A)))

theorem normalize_mono {A B : Subalgebra k K} (h : A ≤ B) : Desingularization.LogRegularModels.normalization A ≤ Desingularization.LogRegularModels.normalization B := fun _ hx =>
  mem_normalization_iff.2 (isIntegral_of_le h (mem_normalization_iff.1 hx))

theorem exists_mul_isIntegral_of_isIntegral_localization {A : Subalgebra k K} {p : Ideal A} (hp : p.IsPrime) {x : K} (hx : IsIntegral (Desingularization.LogRegularModels.localizationAt A p) x) :
    ∃ m : A, m ∉ p ∧ IsIntegral A ((m : K) * x) := by
  let _ : Algebra A (Desingularization.LogRegularModels.localizationAt A p) := (Subalgebra.inclusion (le_localizationAt A p)).toRingHom.toAlgebra
  have : IsScalarTower A (Desingularization.LogRegularModels.localizationAt A p) K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsLocalization p.primeCompl (Desingularization.LogRegularModels.localizationAt A p) := by
    refine ⟨⟨fun y => ?_, fun z => ?_, fun {a b} h => ⟨1, ?_⟩⟩⟩
    · have u := isUnitIn_localizationAt y.2
      exact IsUnit.of_mul_eq_one ⟨_, u.2.2⟩ (Subtype.ext (mul_inv_cancel₀ u.2.1))
    · obtain ⟨a, b, hb, e⟩ := (mem_localizationAt_iff hp).1 z.2
      refine ⟨(a, ⟨b, hb⟩), Subtype.ext ?_⟩
      show (z : K) * b = a
      rw [e, div_mul_cancel₀ _ (coe_ne_zero_of_not_mem hb)]
    · rw [show a = b from Subtype.ext (congrArg Subtype.val h :)]
  obtain ⟨m, hm⟩ := IsIntegral.exists_multiple_integral_of_isLocalization p.primeCompl x hx
  exact ⟨m, m.2, hm⟩

theorem exists_mul_isIntegral_of_mem_spec {A R : Subalgebra k K} (hR : R ∈ Desingularization.LogRegularModels.spec A) {x : K} (hx : IsIntegral R x) :
    ∃ m ∈ A, Desingularization.LogRegularModels.IsUnitIn R m ∧ IsIntegral A (m * x) := by
  obtain ⟨p, hp, rfl⟩ := hR
  obtain ⟨m, hm, h⟩ := exists_mul_isIntegral_of_isIntegral_localization hp hx
  exact ⟨m, m.2, isUnitIn_localizationAt hm, h⟩

end NormalizedBlowupEqNormalizationBlowup

end Desingularization.SemistableReduction.SchemeModels
