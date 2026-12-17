import Desingularization.LogResolution.ResolutionOverIntegers.Complements.LogCoordinateCharts.JacobianMinorNorms
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.UntiltPointOfChartLift
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltChartTheorems
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.UntiltPoint
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltPointOfChartLift
universe u

section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K]
variable {V : PerfectCompleteValuation p O} {ξ : WittVector p O} (R : Subalgebra Λ K) (e0 : R →+* UntiltRing V ξ) [IsDomain (UntiltRing V ξ)]

noncomputable abbrev untiltKernel : Ideal R := RingHom.ker e0

instance instIsPrimeUntiltKernel : (untiltKernel R e0).IsPrime := RingHom.ker_isPrime _

theorem isUnit_untiltField_of_mem_primeCompl : ∀ y : (untiltKernel R e0).primeCompl,
    IsUnit ((algebraMap (UntiltRing V ξ) (UntiltField V ξ)).comp e0 y) := by
  intro y
  have h : e0 y ≠ 0 := fun h => y.2 (RingHom.mem_ker.mpr h)
  exact IsLocalization.map_units (UntiltField V _) (⟨_, mem_nonZeroDivisors_of_ne_zero h⟩ : nonZeroDivisors (UntiltRing V _))

noncomputable def localizationToUntiltField : localizationAt R (untiltKernel R e0) →+* UntiltField V ξ :=
  letI := algebraLocalizationAt R (untiltKernel R e0)
  haveI := isLocalization_localizationAt R (untiltKernel R e0) inferInstance
  IsLocalization.lift (M := (untiltKernel R e0).primeCompl) (isUnit_untiltField_of_mem_primeCompl R e0)

theorem localizationToUntiltField_mk (x : R) :
    localizationToUntiltField R e0 ⟨x, le_localizationAt _ _ x.2⟩ = algebraMap _ (UntiltField V ξ) (e0 x) := by
  let _ := algebraLocalizationAt R (untiltKernel R e0)
  have := isLocalization_localizationAt R (untiltKernel R e0) inferInstance
  exact IsLocalization.lift_eq (M := (untiltKernel R e0).primeCompl) (isUnit_untiltField_of_mem_primeCompl R e0) x

theorem localizationToUntiltField_eq_zero_iff (x : localizationAt R (untiltKernel R e0)) : localizationToUntiltField R e0 x = 0 ↔ ¬ IsUnitIn (localizationAt R (untiltKernel R e0)) (x : K) := by
  obtain ⟨a, b, hb, e⟩ := exists_mul_eq_of_mem_localizationAt R (untiltKernel R e0) inferInstance x x.2
  have hb0 := coe_ne_zero_of_notMem hb
  have e' : x * ⟨b, le_localizationAt _ _ b.2⟩ = ⟨a, le_localizationAt _ _ a.2⟩ := Subtype.ext e
  have he := congrArg (localizationToUntiltField R e0) e'
  rw [map_mul, localizationToUntiltField_mk, localizationToUntiltField_mk] at he
  have hgb : algebraMap _ (UntiltField V ξ) (e0 b) ≠ 0 := by
    have h : e0 b ≠ 0 := fun h => hb (RingHom.mem_ker.mpr h)
    rwa [ne_eq, map_eq_zero_iff _ (IsFractionRing.injective _ _)]
  have key : localizationToUntiltField R e0 x = 0 ↔ a ∈ untiltKernel R e0 := by
    have h2 : e0 a = 0 ↔ algebraMap _ (UntiltField V ξ) (e0 a) = 0 :=
      (map_eq_zero_iff _ (IsFractionRing.injective _ _)).symm
    rw [RingHom.mem_ker, h2, ← he]
    constructor
    · intro h; rw [h, zero_mul]
    · intro h; exact (mul_eq_zero.mp h).resolve_right hgb
  rw [key]
  constructor
  · rintro ha ⟨_, hx0, hxi⟩
    have e1 : x * ⟨(x : K)⁻¹, hxi⟩ = 1 := Subtype.ext (mul_inv_cancel₀ hx0)
    have h3 := congrArg (localizationToUntiltField R e0) e1
    rw [map_mul, map_one, key.mpr ha, zero_mul] at h3
    exact zero_ne_one h3
  · intro hU
    by_contra ha
    apply hU
    have ha0 := coe_ne_zero_of_notMem ha
    have hx : (x : K) = a / b := by rw [eq_div_iff hb0, e]
    refine ⟨x.2, ?_, ?_⟩
    · rw [hx]; exact div_ne_zero ha0 hb0
    · rw [hx, inv_div, div_eq_mul_inv]
      exact Subalgebra.mul_mem _ (le_localizationAt _ _ b.2) (inv_mem_localizationAt _ _ ha)

variable [Algebra Λ (WittVector p O)]

noncomputable def localizationToUntiltFieldAlgHom (hΛ : ∀ a : Λ, e0 (algebraMap Λ R a) = algebraMap Λ (UntiltRing V ξ) a) :
    localizationAt R (untiltKernel R e0) →ₐ[Λ] UntiltField V ξ :=
  { localizationToUntiltField R e0 with
    commutes' := fun a => by
      have h1 : (algebraMap Λ (localizationAt R (untiltKernel R e0)) a) =
          ⟨algebraMap Λ R a, le_localizationAt _ _ (algebraMap Λ R a).2⟩ := rfl
      show localizationToUntiltField R e0 (algebraMap Λ (localizationAt R (untiltKernel R e0)) a) = _
      rw [h1, localizationToUntiltField_mk, hΛ]
      exact (IsScalarTower.algebraMap_apply Λ (UntiltRing V _) (UntiltField V _) a).symm }

noncomputable def untiltPointOfRingHom (hd : IsDistinguished V ξ) (hΛ : ∀ a : Λ, e0 (algebraMap Λ R a) = algebraMap Λ (UntiltRing V ξ) a) :
    UntiltPoint V Λ K where
  ξ := ξ
  dist := hd
  R := localizationAt R (untiltKernel R e0)
  η := localizationToUntiltFieldAlgHom R e0 hΛ
  ker := localizationToUntiltField_eq_zero_iff R e0

end
end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.UntiltPoint
