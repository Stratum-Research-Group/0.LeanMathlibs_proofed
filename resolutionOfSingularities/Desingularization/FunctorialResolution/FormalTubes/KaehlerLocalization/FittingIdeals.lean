import Desingularization.FunctorialResolution.FormalTubes.FittingBaseChange
open Polynomial TensorProduct

universe u

namespace Desingularization.FunctorialResolution.FormalTubes

namespace KaehlerLocalization

theorem fittingIdeal_le_of_linearEquiv {R M M' : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup M'] [Module R M'] (e : M ≃ₗ[R] M') (j : ℕ) :
    fittingIdeal R M j ≤ fittingIdeal R M' j := by
  rw [fittingIdeal.eq_1, fittingIdeal.eq_1]
  refine iSup_le fun n => iSup_le fun m => iSup_le fun hm => ?_
  have hspan : Submodule.span R (Set.range (e ∘ m)) = ⊤ := by
    rw [Set.range_comp, ← LinearEquiv.coe_coe, Submodule.span_image, hm, Submodule.map_top]
    exact LinearEquiv.range e
  refine le_iSup_of_le n (le_iSup_of_le (e ∘ m) (le_iSup_of_le hspan ?_))
  refine Ideal.span_mono ?_
  rintro x ⟨r, c, hr, rfl⟩
  refine ⟨r, c, fun a => ?_, rfl⟩
  have h0 := congrArg e (hr a)
  simpa [map_sum, map_smul] using h0

theorem fittingIdeal_eq_of_linearEquiv {R M M' : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup M'] [Module R M'] (e : M ≃ₗ[R] M') (j : ℕ) :
    fittingIdeal R M j = fittingIdeal R M' j := by
  exact le_antisymm (fittingIdeal_le_of_linearEquiv e j) (fittingIdeal_le_of_linearEquiv e.symm j)

section

variable {R B B' : Type u} [CommRing R] [CommRing B] [CommRing B'] [Algebra R B] [Algebra B B']
  [Algebra R B'] [IsScalarTower R B B'] (b : B) [IsLocalization.Away b B']

include b in
theorem finiteType_of_localization [hfg : Algebra.FiniteType R B] : Algebra.FiniteType R B' := by
  haveI : Algebra.FinitePresentation B B' := IsLocalization.Away.finitePresentation b
  exact Algebra.FiniteType.trans hfg inferInstance

include b in
theorem fittingIdeal_kaehler_map [Algebra.FiniteType R B] (j : ℕ) :
    fittingIdeal B' (KaehlerDifferential R B') j =
      (fittingIdeal B (KaehlerDifferential R B) j).map (algebraMap B B') := by
  haveI : Algebra.FormallyEtale B B' :=
    Algebra.FormallyEtale.of_isLocalization (Submonoid.powers b)
  rw [← fittingIdeal_eq_of_linearEquiv (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale R B B') j]
  exact fittingIdeal_baseChange B B' (KaehlerDifferential R B) j inferInstance

include b in
theorem finrank_kaehler_fiber_of_localization (T : B) (D : ℕ)
    (h : ∀ p : PrimeSpectrum (Localization.Away T),
      Module.finrank p.asIdeal.ResidueField (TensorProduct (Localization.Away T)
        p.asIdeal.ResidueField (KaehlerDifferential R (Localization.Away T))) = D) :
    ∀ p : PrimeSpectrum (Localization.Away (algebraMap B B' T)),
      Module.finrank p.asIdeal.ResidueField (TensorProduct (Localization.Away (algebraMap B B' T))
        p.asIdeal.ResidueField (KaehlerDifferential R (Localization.Away (algebraMap B B' T)))) = D := by
  intro p
  haveI : Algebra.FormallyEtale B B' :=
    Algebra.FormallyEtale.of_isLocalization (Submonoid.powers b)
  set A := Localization.Away T
  set A' := Localization.Away (algebraMap B B' T)
  haveI : IsScalarTower R B A' := IsScalarTower.of_algebraMap_eq fun r => by
    rw [IsScalarTower.algebraMap_apply R B' A', IsScalarTower.algebraMap_apply R B B',
      ← IsScalarTower.algebraMap_apply B B' A']
  have hunit : IsUnit (Algebra.ofId B A' T) := by
    change IsUnit (algebraMap B A' T)
    rw [IsScalarTower.algebraMap_apply B B' A']
    exact IsLocalization.Away.algebraMap_isUnit _
  let f : A →ₐ[B] A' := IsLocalization.Away.liftAlgHom T hunit
  let q : PrimeSpectrum A := PrimeSpectrum.comap f.toRingHom p
  let φ : q.asIdeal.ResidueField →ₐ[B] p.asIdeal.ResidueField :=
    Ideal.ResidueField.mapₐ q.asIdeal p.asIdeal f rfl
  letI : Algebra q.asIdeal.ResidueField p.asIdeal.ResidueField := φ.toRingHom.toAlgebra
  haveI : IsScalarTower B q.asIdeal.ResidueField p.asIdeal.ResidueField :=
    IsScalarTower.of_algebraMap_eq fun x => (φ.commutes x).symm
  have E1 := KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale R B A'
  have E2 := KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale R B A
  have e1 := (LinearEquiv.baseChange A' p.asIdeal.ResidueField _ _ E1.symm) ≪≫ₗ
    TensorProduct.AlgebraTensorModule.cancelBaseChange B A' p.asIdeal.ResidueField
      p.asIdeal.ResidueField (KaehlerDifferential R B)
  have e2 := (LinearEquiv.baseChange A q.asIdeal.ResidueField _ _ E2.symm) ≪≫ₗ
    TensorProduct.AlgebraTensorModule.cancelBaseChange B A q.asIdeal.ResidueField
      q.asIdeal.ResidueField (KaehlerDifferential R B)
  have e3 := (TensorProduct.AlgebraTensorModule.cancelBaseChange B q.asIdeal.ResidueField
      p.asIdeal.ResidueField p.asIdeal.ResidueField (KaehlerDifferential R B)).symm
  rw [e1.finrank_eq, e3.finrank_eq, Module.finrank_baseChange, ← e2.finrank_eq]
  exact h q

end

end KaehlerLocalization

open KaehlerLocalization

namespace GenericallySmoothFamily

variable {k : Type u} [Field k] {B : Type u} [CommRing B] [Algebra k B]

theorem isScalarTower_localization_away (T b : B) :
    @IsScalarTower k[X] B (Localization.Away b) (polynomialAlgebraOf (k := k) T).toSMul Algebra.toSMul
      (polynomialAlgebraOf (k := k) (algebraMap B (Localization.Away b) T)).toSMul := by
  letI i1 : Algebra k[X] B := polynomialAlgebraOf (k := k) T
  letI i2 : Algebra k[X] (Localization.Away b) :=
    polynomialAlgebraOf (k := k) (algebraMap B (Localization.Away b) T)
  refine IsScalarTower.of_algebraMap_eq fun x => ?_
  change Polynomial.aeval (algebraMap B (Localization.Away b) T) x =
    algebraMap B (Localization.Away b) (Polynomial.aeval T x)
  exact Polynomial.aeval_algebraMap_apply _ _ _

end GenericallySmoothFamily

end Desingularization.FunctorialResolution.FormalTubes
