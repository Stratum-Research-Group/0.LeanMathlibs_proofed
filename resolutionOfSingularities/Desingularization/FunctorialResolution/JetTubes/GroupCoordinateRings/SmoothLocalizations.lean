import Desingularization.FunctorialResolution.JetTubes.GroupCoordinateRings.FinitenessAndNormality
import Desingularization.Statements
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.RegularParametersSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.CloseUpSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.IdealSheafBasicsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LocallyGeneratedIdealsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupPropertiesSupplement
import Desingularization.SemistableReduction.SeriesFamilies.DeformationDefs
import Desingularization.StatementDefinitionsSupplement
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000

universe u

namespace Desingularization.FunctorialResolution.JetTubes

open Desingularization.FunctorialResolution.GroupoidSmoothness Desingularization.FunctorialResolution.GroupoidQuotient Desingularization.FunctorialResolution.GroupoidSmoothness.Rees Desingularization.FunctorialResolution.FormalTubes Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.BirationalAlgebra Desingularization.FunctorialResolution.VectorExtensionGroup Desingularization.Functorial.StableCharts Desingularization.FunctorialResolution.JetTubes.CoefficientExtension MvPolynomial

noncomputable section

namespace GroupCoordinateRings

variable {k K : Type u} [Field k] [Field K] [Algebra k K] {r L : ℕ}

def toLocalizedGroupRing (B : Subalgebra k K) (h : _root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K) : B →+* localizedCoordinateRing r L B h :=
  ((algebraMap K (_root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K)).comp B.val.toRingHom).codRestrict (localizedCoordinateRing r L B h).toSubsemiring
    (fun b => Desingularization.Functorial.StableCharts.mem_away_of_mem _ _ (algebraMap_mem_extRing B b.2))

def polynomialToLocalizedGroupRing (B : Subalgebra k K) (h : _root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K) : MvPolynomial (Coordinate r L) B →+* localizedCoordinateRing r L B h :=
  (Desingularization.Functorial.StableCharts.toFunctionField r L B).codRestrict (localizedCoordinateRing r L B h).toSubsemiring (fun p => Desingularization.Functorial.StableCharts.mem_away_of_mem _ _ (Desingularization.Functorial.StableCharts.toFunctionField_mem B p))

abbrev localizedGroupRingAlgebra (B : Subalgebra k K) (h : _root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K) : Algebra B (localizedCoordinateRing r L B h) := (toLocalizedGroupRing B h).toAlgebra

theorem isLocalization_localizedGroupRing (B : Subalgebra k K) {h : _root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K} {s : MvPolynomial (Coordinate r L) B} (hs0 : Desingularization.Functorial.StableCharts.toFunctionField r L B s ≠ 0)
    (hsinv : (Desingularization.Functorial.StableCharts.toFunctionField r L B s)⁻¹ ∈ localizedCoordinateRing r L B h) (hrep : ∀ c ∈ localizedCoordinateRing r L B h, Desingularization.Functorial.StableCharts.HasPowerDenominator B s c) :
    @IsLocalization.Away _ _ s (localizedCoordinateRing r L B h) _ (polynomialToLocalizedGroupRing B h).toAlgebra := by
  let _ : Algebra (MvPolynomial (Coordinate r L) B) (localizedCoordinateRing r L B h) :=
    (polynomialToLocalizedGroupRing B h).toAlgebra
  show IsLocalization (Submonoid.powers s) (localizedCoordinateRing r L B h)
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨_, n, rfl⟩
    rw [map_pow]
    refine IsUnit.pow n (isUnit_iff_exists_inv.mpr ⟨⟨_, hsinv⟩, Subtype.ext ?_⟩)
    exact mul_inv_cancel₀ hs0
  · rintro ⟨c, hc⟩
    obtain ⟨P, N, hP⟩ := hrep c hc
    refine ⟨⟨P, ⟨s ^ N, N, rfl⟩⟩, Subtype.ext ?_⟩
    show c * Desingularization.Functorial.StableCharts.toFunctionField r L B (s ^ N) = Desingularization.Functorial.StableCharts.toFunctionField r L B P
    rw [map_pow]
    exact hP
  · intro x y hxy
    refine ⟨1, ?_⟩
    rw [OneMemClass.coe_one, one_mul, one_mul]
    exact Desingularization.Functorial.StableCharts.toFunctionField_injective B (congrArg Subtype.val hxy)

private theorem exists_localizing_denominator (B : Subalgebra k K) {h : _root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K} (hh : h ∈ coordinateRing r L B) :
    ∃ s : MvPolynomial (Coordinate r L) B, Desingularization.Functorial.StableCharts.toFunctionField r L B s ≠ 0 ∧
      (Desingularization.Functorial.StableCharts.toFunctionField r L B s)⁻¹ ∈ localizedCoordinateRing r L B h ∧
      ∀ c ∈ localizedCoordinateRing r L B h, Desingularization.Functorial.StableCharts.HasPowerDenominator B s c := by
  have hdet0 : Desingularization.Functorial.StableCharts.toFunctionField r L B (determinant r L B) ≠ 0 := by
    rw [Desingularization.Functorial.StableCharts.toFunctionField_det]
    exact Desingularization.Functorial.StableCharts.det_ne_zero K
  have hdetinv : (Desingularization.Functorial.StableCharts.toFunctionField r L B (determinant r L B))⁻¹ ∈ localizedCoordinateRing r L B h :=
    Desingularization.Functorial.StableCharts.mem_away_of_mem B h (Desingularization.Functorial.StableCharts.det_inv_mem B)
  have hgen : ∀ (s : MvPolynomial (Coordinate r L) B),
      (∀ c ∈ ((coordinateRing r L B : Set (_root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K)) ∪ {h⁻¹}), Desingularization.Functorial.StableCharts.HasPowerDenominator B s c) →
      ∀ c ∈ localizedCoordinateRing r L B h, Desingularization.Functorial.StableCharts.HasPowerDenominator B s c :=
    fun s hs c hc => Desingularization.Functorial.StableCharts.hasPowerDenominator_adjoin B s hs hc
  by_cases h0 : h = 0
  · refine ⟨determinant r L B, hdet0, hdetinv, hgen _ ?_⟩
    rintro c (hc | hc)
    · exact Desingularization.Functorial.StableCharts.hasPowerDenominator_det_of_mem B hc
    · rw [Set.mem_singleton_iff, h0, inv_zero] at hc
      subst hc
      exact ⟨0, 0, by simp⟩
  · obtain ⟨P, N, hP⟩ := Desingularization.Functorial.StableCharts.hasPowerDenominator_det_of_mem B hh
    refine ⟨determinant r L B * P, ?_, ?_, hgen _ ?_⟩
    · rw [map_mul, ← hP]
      exact mul_ne_zero hdet0 (mul_ne_zero h0 (pow_ne_zero _ hdet0))
    · rw [map_mul, ← hP, mul_inv, mul_inv, ← inv_pow]
      exact Subalgebra.mul_mem _ hdetinv
        (Subalgebra.mul_mem _ (Desingularization.Functorial.StableCharts.inv_mem_away B h) (Subalgebra.pow_mem _ hdetinv N))
    · rintro c (hc | hc)
      · obtain ⟨Q, M, hQ⟩ := Desingularization.Functorial.StableCharts.hasPowerDenominator_det_of_mem B hc
        refine ⟨Q * P ^ M, M, ?_⟩
        simp only [map_mul, map_pow]
        rw [← hQ]
        ring
      · rw [Set.mem_singleton_iff] at hc
        subst hc
        refine ⟨determinant r L B ^ (N + 1), 1, ?_⟩
        simp only [map_mul, map_pow, pow_one]
        rw [← hP, inv_mul_eq_iff_eq_mul₀ h0]
        ring

theorem smooth_localizedGroupRing (B : Subalgebra k K) {h : _root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K} (hh : h ∈ coordinateRing r L B) :
    @Algebra.Smooth B _ (localizedCoordinateRing r L B h) _ (localizedGroupRingAlgebra B h) := by
  obtain ⟨s, hs0, hsinv, hrep⟩ := exists_localizing_denominator B hh
  let _ : Algebra B (localizedCoordinateRing r L B h) := localizedGroupRingAlgebra B h
  let _ : Algebra (MvPolynomial (Coordinate r L) B) (localizedCoordinateRing r L B h) :=
    (polynomialToLocalizedGroupRing B h).toAlgebra
  have : IsLocalization.Away s (localizedCoordinateRing r L B h) :=
    isLocalization_localizedGroupRing B hs0 hsinv hrep
  have : IsScalarTower B (MvPolynomial (Coordinate r L) B) (localizedCoordinateRing r L B h) := by
    refine IsScalarTower.of_algebraMap_eq fun b => Subtype.ext ?_
    show algebraMap K (_root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K) (b : K) =
      Desingularization.Functorial.StableCharts.toFunctionField r L B (algebraMap B (MvPolynomial (Coordinate r L) B) b)
    rw [MvPolynomial.algebraMap_eq, Desingularization.Functorial.StableCharts.toFunctionField_C]
  have : Algebra.Smooth (MvPolynomial (Coordinate r L) B) (localizedCoordinateRing r L B h) :=
    Algebra.Smooth.of_isLocalization_Away s
  have : Algebra.Smooth B (MvPolynomial (Coordinate r L) B) := by constructor <;> infer_instance
  exact Algebra.Smooth.comp B (MvPolynomial (Coordinate r L) B) (localizedCoordinateRing r L B h)

theorem integrallyClosed_span_localizedGroupRing (hIS : Desingularization.FunctorialResolution.Ingredients.IntegralClosureIdealSmoothBaseChange.{u}) (B : Subalgebra k K) [IsNoetherianRing B] {h : _root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K}
    (hh : h ∈ coordinateRing r L B) (G : Set K) (hG : G ⊆ B)
    (hicl : Desingularization.FunctorialResolution.Ingredients.integralClosureSet (Ideal.span {x : B | (x : K) ∈ G}) = ((Ideal.span {x : B | (x : K) ∈ G} : Ideal B) : Set B)) :
    Desingularization.FunctorialResolution.Ingredients.integralClosureSet (Ideal.span {x : localizedCoordinateRing r L B h | ∃ s ∈ G, (x : _root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K) = algebraMap K (_root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K) s}) =
      ((Ideal.span {x : localizedCoordinateRing r L B h | ∃ s ∈ G, (x : _root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K) = algebraMap K (_root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K) s} : Ideal (localizedCoordinateRing r L B h)) :
        Set (localizedCoordinateRing r L B h)) := by
  let _ : Algebra B (localizedCoordinateRing r L B h) := localizedGroupRingAlgebra B h
  have : Algebra.Smooth B (localizedCoordinateRing r L B h) := smooth_localizedGroupRing B hh
  have key := hIS B (localizedCoordinateRing r L B h) (Ideal.span {x : B | (x : K) ∈ G})
  rw [hicl] at key
  have hmap : Ideal.map (algebraMap B (localizedCoordinateRing r L B h)) (Ideal.span {x : B | (x : K) ∈ G}) =
      Ideal.span {x : localizedCoordinateRing r L B h | ∃ s ∈ G, (x : _root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K) = algebraMap K (_root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K) s} := by
    rw [Ideal.map_span]
    congr 1
    ext x
    constructor
    · rintro ⟨b, hb, rfl⟩
      exact ⟨b, hb, rfl⟩
    · rintro ⟨s, hs, hx⟩
      exact ⟨⟨s, hG hs⟩, hs, Subtype.ext hx.symm⟩
  rw [← hmap]
  exact key.symm

end GroupCoordinateRings

end

end Desingularization.FunctorialResolution.JetTubes
