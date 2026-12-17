import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GRingsOfFiniteType.GRingsOfFiniteType
open TensorProduct

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.GRingBaseChange

open Desingularization.LogResolution.ExistenceOfResolution Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CohenStructureAndGRings

theorem isRegularAlgLocalizationTarget : IsRegularAlgLocalizationTarget.{u} := by
  intro R S S' _ _ _ _ _ _ _ M _ h
  obtain ⟨hfl, hfib⟩ := h
  refine ⟨?_, ?_⟩
  · haveI : Module.Flat S S' := IsLocalization.flat S' M
    exact Module.Flat.trans R S S'
  · intro P _ K _ _ _ _ hK
    obtain ⟨hN, hreg⟩ := hfib P K hK
    letI : Algebra (S ⊗[R] K) (S' ⊗[R] K) :=
      (Algebra.TensorProduct.map (IsScalarTower.toAlgHom R S S') (AlgHom.id R K)).toRingHom.toAlgebra
    haveI : IsScalarTower S (S ⊗[R] K) (S' ⊗[R] K) := IsScalarTower.of_algebraMap_eq (fun s => by
      show algebraMap S S' s ⊗ₜ[R] (1 : K) = Algebra.TensorProduct.map (IsScalarTower.toAlgHom R S S') (AlgHom.id R K)
        (s ⊗ₜ[R] (1 : K))
      rw [Algebra.TensorProduct.map_tmul]
      rfl)
    haveI hL : IsLocalization (Algebra.algebraMapSubmonoid (S ⊗[R] K) M) (S' ⊗[R] K) :=
      IsLocalization.tensorProduct_tensorProduct R K M S' (by
        ext k
        show Algebra.TensorProduct.map (IsScalarTower.toAlgHom R S S') (AlgHom.id R K) ((1 : S) ⊗ₜ[R] k) =
          (1 : S') ⊗ₜ[R] k
        rw [Algebra.TensorProduct.map_tmul, map_one]
        rfl)
    refine ⟨IsLocalization.isNoetherianRing (Algebra.algebraMapSubmonoid (S ⊗[R] K) M) _ hN, ?_⟩
    intro Q _
    haveI : IsLocalization.AtPrime (Localization.AtPrime Q) (Q.comap (algebraMap (S ⊗[R] K) (S' ⊗[R] K))) :=
      IsLocalization.isLocalization_isLocalization_atPrime_isLocalization
        (M := Algebra.algebraMapSubmonoid (S ⊗[R] K) M) (T := Localization.AtPrime Q) (p := Q)
    haveI := hreg (Q.comap (algebraMap (S ⊗[R] K) (S' ⊗[R] K)))
    exact IsRegularLocalRing.of_ringEquiv
      (IsLocalization.algEquiv (Q.comap (algebraMap (S ⊗[R] K) (S' ⊗[R] K))).primeCompl
        (Localization.AtPrime (Q.comap (algebraMap (S ⊗[R] K) (S' ⊗[R] K)))) (Localization.AtPrime Q)).toRingEquiv

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.GRingBaseChange
