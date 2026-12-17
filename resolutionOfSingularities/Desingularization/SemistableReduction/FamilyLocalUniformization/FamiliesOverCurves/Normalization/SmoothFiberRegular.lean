import Desingularization.SemistableReduction.FamilyLocalUniformization.FamiliesOverCurves.Normalization.LocalModelGluing
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.BaseChangeComponents.StandardSmoothRegular
import Mathlib.RingTheory.LocalRing.ResidueField.Fiber
open AlgebraicGeometry CategoryTheory
universe u
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.IsRegularLocalRingFiberOfStandardSmooth

theorem isRegularLocalRing_localization_quotient_of_eq {R A : Type u} [CommRing R] [CommRing A] [Algebra R A] (P P' : Ideal A) [P.IsPrime] [P'.IsPrime]
    (h : P' = P) (p : Ideal R)
    (H : IsRegularLocalRing (Localization.AtPrime P' ⧸ (p.map (algebraMap R A)).map (algebraMap A (Localization.AtPrime P')))) :
    IsRegularLocalRing (Localization.AtPrime P ⧸ p.map (algebraMap R (Localization.AtPrime P))) := by
  subst h
  rwa [Ideal.map_map, ← IsScalarTower.algebraMap_eq] at H

end Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.IsRegularLocalRingFiberOfStandardSmooth

namespace Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr

theorem isRegularLocalRingFiberOfStandardSmooth : Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.IsRegularLocalRingFiberOfStandardSmooth.{u} := by
  intro R A _ _ _ hA P hP
  have hp : (P.comap (algebraMap R A)).IsPrime := Ideal.comap_isPrime _ P
  let e := PrimeSpectrum.preimageEquivFiber R A ⟨P.comap (algebraMap R A), hp⟩
  let P0 : PrimeSpectrum.comap (algebraMap R A) ⁻¹' {⟨P.comap (algebraMap R A), hp⟩} := ⟨⟨P, hP⟩, rfl⟩
  let Q : PrimeSpectrum ((P.comap (algebraMap R A)).Fiber A) := e P0
  have hQ : Q.asIdeal.comap (Algebra.TensorProduct.includeRight : A →ₐ[R] (P.comap (algebraMap R A)).Fiber A) = P := by
    have := congrArg (fun x => x.1.asIdeal) (e.symm_apply_apply P0)
    exact this
  have hreg : IsRegularLocalRing (Localization.AtPrime Q.asIdeal) :=
    Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.SmoothRegularity.isRegularLocalRing_localization_of_isStandardSmooth (P.comap (algebraMap R A)).ResidueField ((P.comap (algebraMap R A)).Fiber A) inferInstance Q.asIdeal
  have H := IsRegularLocalRing.of_ringEquiv (Ideal.Fiber.algEquivAux₂ (P.comap (algebraMap R A)) Q.asIdeal).toRingEquiv
  exact Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.IsRegularLocalRingFiberOfStandardSmooth.isRegularLocalRing_localization_quotient_of_eq P _ hQ _ H

end Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr
