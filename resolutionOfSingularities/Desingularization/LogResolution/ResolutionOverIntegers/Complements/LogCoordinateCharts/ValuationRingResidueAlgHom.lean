import Desingularization.LogResolution.ResolutionOverIntegers.Complements.LogCoordinateCharts.TranscendenceDegreeFractionRing
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.IdealNormBounds
import Desingularization.LogResolution.ResolutionOverIntegers.Complements.LogCoordinateCharts.DivisorData
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.WeightedHomogeneousPolynomials
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.CoordinateEvaluation
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.LogChartAlgebra.LogCharts
import Desingularization.LogResolution.FunctionFieldModels.FunctionFieldModels
import Desingularization.LogResolution.LogChartAlgebra.LocalSubrings
import Desingularization.LogResolution.ResolutionOverIntegers.BlowupFlatBaseChange.RegularLocalizationPolynomial
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.TranscendenceDegree
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
universe u

attribute [local instance] FractionRing.liftAlgebra

section
variable {Λ : Type u} [CommRing Λ] [IsDomain Λ] {L : Type u} [Field L] [Algebra Λ L] [FaithfulSMul Λ L]
  {K' : Type u} [Field K'] [Algebra Λ K'] [FaithfulSMul Λ K']
  {η : Subalgebra Λ L} {ρ : η →ₐ[Λ] K'}

theorem isUnitIn_algebraMap (hker : ∀ x : η, ρ x = 0 ↔ ¬ IsUnitIn η (x : L)) {c : Λ} (hc : c ≠ 0) :
    IsUnitIn η (algebraMap Λ L c) := by
  by_contra h
  have h1 := (hker (algebraMap Λ η c)).2 (by simpa using h)
  rw [AlgHom.commutes] at h1
  exact hc ((FaithfulSMul.algebraMap_injective Λ K') (by simpa using h1))

theorem algebraMap_fractionRing_mem (hker : ∀ x : η, ρ x = 0 ↔ ¬ IsUnitIn η (x : L)) (c : FractionRing Λ) :
    algebraMap (FractionRing Λ) L c ∈ η := by
  obtain ⟨⟨x, y⟩, rfl⟩ := IsLocalization.mk'_surjective (nonZeroDivisors Λ) c
  rw [FractionRing.algebraMap_liftAlgebra, IsFractionRing.lift_mk', div_eq_mul_inv]
  exact mul_mem (η.algebraMap_mem x) (isUnitIn_algebraMap hker (nonZeroDivisors.ne_zero y.2)).2.2

def valuationRingOverFractionField (hker : ∀ x : η, ρ x = 0 ↔ ¬ IsUnitIn η (x : L)) : Subalgebra (FractionRing Λ) L :=
  ⟨η.toSubsemiring, algebraMap_fractionRing_mem hker⟩

def inclusion (B : Subalgebra (FractionRing Λ) L) (h : ∀ x ∈ B, x ∈ η) : B →+* η where
  toFun x := ⟨x, h x x.2⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

theorem apply_algebraMap_fractionRing (hker : ∀ x : η, ρ x = 0 ↔ ¬ IsUnitIn η (x : L)) (c : FractionRing Λ) :
    ρ ⟨algebraMap (FractionRing Λ) L c, algebraMap_fractionRing_mem hker c⟩ = algebraMap (FractionRing Λ) K' c := by
  obtain ⟨⟨x, y⟩, rfl⟩ := IsLocalization.mk'_surjective (nonZeroDivisors Λ) c
  have hy : (y : Λ) ≠ 0 := nonZeroDivisors.ne_zero y.2
  have hyL : algebraMap Λ L y ≠ 0 := by
    intro h; exact hy ((FaithfulSMul.algebraMap_injective Λ L) (by simpa using h))
  have hyK : algebraMap Λ K' y ≠ 0 := by
    intro h; exact hy ((FaithfulSMul.algebraMap_injective Λ K') (by simpa using h))
  have e : (⟨algebraMap (FractionRing Λ) L (IsLocalization.mk' _ x y), algebraMap_fractionRing_mem hker _⟩ : η) *
      algebraMap Λ η y = algebraMap Λ η x := by
    apply Subtype.ext
    simp only [Subalgebra.coe_mul, Subalgebra.coe_algebraMap]
    rw [FractionRing.algebraMap_liftAlgebra, IsFractionRing.lift_mk', div_mul_cancel₀ _ hyL]
  have e2 := congrArg ρ e
  rw [map_mul, AlgHom.commutes, AlgHom.commutes] at e2
  have e3 : algebraMap (FractionRing Λ) K' (IsLocalization.mk' _ x y) = algebraMap Λ K' x / algebraMap Λ K' y := by
    rw [FractionRing.algebraMap_liftAlgebra, IsFractionRing.lift_mk']
  show ρ ⟨_, _⟩ = algebraMap (FractionRing Λ) K' (IsLocalization.mk' _ x y)
  rw [e3, eq_div_iff hyK]
  exact e2

noncomputable def residueAlgHom (hker : ∀ x : η, ρ x = 0 ↔ ¬ IsUnitIn η (x : L)) (B : Subalgebra (FractionRing Λ) L)
    (h : ∀ x ∈ B, x ∈ η) : B →ₐ[FractionRing Λ] K' :=
  { (ρ : η →+* K').comp (inclusion B h) with
    commutes' := fun c => apply_algebraMap_fractionRing hker c }

theorem residueAlgHom_apply (hker : ∀ x : η, ρ x = 0 ↔ ¬ IsUnitIn η (x : L)) (B : Subalgebra (FractionRing Λ) L)
    (h : ∀ x ∈ B, x ∈ η) (x : B) : residueAlgHom hker B h x = ρ ⟨x, h x x.2⟩ := rfl

end

end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.TranscendenceDegree
