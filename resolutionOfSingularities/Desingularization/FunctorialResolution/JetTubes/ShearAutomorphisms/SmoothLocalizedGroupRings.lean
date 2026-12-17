import Desingularization.FunctorialResolution.JetTubes.ShearAutomorphisms.FieldAutomorphismsOfLocalizations
import Desingularization.FunctorialResolution.JetTubes.CoefficientExtension.Normalization
import Desingularization.FunctorialResolution.JetTubes.CoefficientExtension.NearOneExpansions
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.StatementDefinitionsSupplement
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000

open MvPolynomial Desingularization.FunctorialResolution.VectorExtensionGroup Desingularization.Functorial.StableCharts

universe u

namespace Desingularization.FunctorialResolution.JetTubes.ShearAutomorphisms

noncomputable section

variable {k K : Type u} [Field k] [Field K] [Algebra k K] {r L : ℕ}

def baseToLocalizedGroupRing (B : Subalgebra k K) (h : _root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K) : B →+* localizedCoordinateRing r L B h where
  toFun b := ⟨algebraMap K (_root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K) b, Desingularization.Functorial.StableCharts.mem_away_of_mem B h (CoefficientExtension.algebraMap_mem_extRing B b.2)⟩
  map_one' := by ext; simp
  map_mul' a b := by ext; simp
  map_zero' := by ext; simp
  map_add' a b := by ext; simp

def polynomialToLocalizedGroupRing (B : Subalgebra k K) (h : _root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K) : MvPolynomial (Coordinate r L) B →+* localizedCoordinateRing r L B h :=
  (Desingularization.Functorial.StableCharts.toFunctionField r L B).codRestrict (localizedCoordinateRing r L B h).toSubring (fun P => Desingularization.Functorial.StableCharts.mem_away_of_mem B h (Desingularization.Functorial.StableCharts.toFunctionField_mem B P))

theorem polynomialToLocalizedGroupRing_coe (B : Subalgebra k K) (h : _root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K) (P : MvPolynomial (Coordinate r L) B) :
    ((polynomialToLocalizedGroupRing B h P : localizedCoordinateRing r L B h) : _root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K) = Desingularization.Functorial.StableCharts.toFunctionField r L B P := rfl

theorem polynomialToLocalizedGroupRing_C (B : Subalgebra k K) (h : _root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K) (b : B) : polynomialToLocalizedGroupRing B h (C b) = baseToLocalizedGroupRing B h b := by
  apply Subtype.ext
  rw [polynomialToLocalizedGroupRing_coe, Desingularization.Functorial.StableCharts.toFunctionField_C]
  rfl

theorem exists_isLocalization_localizedGroupRing (B : Subalgebra k K) {h : _root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K} (hh : h ∈ coordinateRing r L B) :
    ∃ s : MvPolynomial (Coordinate r L) B, @IsLocalization.Away _ _ s (localizedCoordinateRing r L B h) _ (polynomialToLocalizedGroupRing B h).toAlgebra := by
  obtain ⟨s, hs0, hsinv, hden⟩ := Desingularization.Functorial.StableCharts.exists_common_denominator B hh
  refine ⟨s, ?_⟩
  let _ := (polynomialToLocalizedGroupRing B h).toAlgebra
  refine IsLocalization.Away.mk s ?_ ?_ ?_
  · refine isUnit_iff_exists_inv.mpr ⟨⟨_, hsinv⟩, ?_⟩
    apply Subtype.ext
    show Desingularization.Functorial.StableCharts.toFunctionField r L B s * (Desingularization.Functorial.StableCharts.toFunctionField r L B s)⁻¹ = 1
    exact mul_inv_cancel₀ hs0
  · intro z
    obtain ⟨P, N, hP⟩ := hden z z.2
    refine ⟨N, P, ?_⟩
    apply Subtype.ext
    show (z : _root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K) * Desingularization.Functorial.StableCharts.toFunctionField r L B s ^ N = Desingularization.Functorial.StableCharts.toFunctionField r L B P
    exact hP
  · intro a b hab
    refine ⟨0, ?_⟩
    have hab' : Desingularization.Functorial.StableCharts.toFunctionField r L B a = Desingularization.Functorial.StableCharts.toFunctionField r L B b := congrArg Subtype.val hab
    rw [Desingularization.Functorial.StableCharts.toFunctionField_injective B hab']

theorem smooth_localizedGroupRing (B : Subalgebra k K) {h : _root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K} (hh : h ∈ coordinateRing r L B) :
    @Algebra.Smooth B _ (localizedCoordinateRing r L B h) _ (baseToLocalizedGroupRing B h).toAlgebra := by
  obtain ⟨s, hs⟩ := exists_isLocalization_localizedGroupRing B hh
  let _ := (polynomialToLocalizedGroupRing B h).toAlgebra
  let _ := (baseToLocalizedGroupRing B h).toAlgebra
  have : Algebra.Smooth B (MvPolynomial (Coordinate r L) B) :=
    Algebra.Smooth.mk (finitePresentation := Algebra.FinitePresentation.mvPolynomial B B (Coordinate r L))
  have : Algebra.Smooth (MvPolynomial (Coordinate r L) B) (localizedCoordinateRing r L B h) :=
    Algebra.Smooth.of_isLocalization_Away s
  have : IsScalarTower B (MvPolynomial (Coordinate r L) B) (localizedCoordinateRing r L B h) :=
    IsScalarTower.of_algebraMap_eq (fun b => (polynomialToLocalizedGroupRing_C B h b).symm)
  exact Algebra.Smooth.comp B (MvPolynomial (Coordinate r L) B) (localizedCoordinateRing r L B h)

theorem integrallyClosed_map_localizedGroupRing (hIS : Desingularization.FunctorialResolution.Ingredients.IntegralClosureIdealSmoothBaseChange.{u}) (B : Subalgebra k K) [IsNoetherianRing B] {h : _root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K}
    (hh : h ∈ coordinateRing r L B) (I : Ideal B) (hI : Desingularization.FunctorialResolution.Ingredients.integralClosureSet I = (I : Set B)) :
    Desingularization.FunctorialResolution.Ingredients.integralClosureSet (I.map (baseToLocalizedGroupRing B h)) = ((I.map (baseToLocalizedGroupRing B h) : Ideal (localizedCoordinateRing r L B h)) : Set (localizedCoordinateRing r L B h)) := by
  let _ := (baseToLocalizedGroupRing B h).toAlgebra
  have := smooth_localizedGroupRing B hh
  have key := hIS B (localizedCoordinateRing r L B h) I
  rw [hI] at key
  exact key.symm

end

end Desingularization.FunctorialResolution.JetTubes.ShearAutomorphisms
