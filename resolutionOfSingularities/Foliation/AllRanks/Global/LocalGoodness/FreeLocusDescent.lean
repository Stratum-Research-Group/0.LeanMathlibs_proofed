import Foliation.AllRanks.Global.FieldCriterion.FreenessDescentFlatLocal

set_option linter.style.haveILetI false

namespace Foliation.AllRanks.Global.LocalGoodness

open Module TensorProduct

theorem mem_freeLocus_comap_of_isBaseChange {A B M N : Type*} [CommRing A] [CommRing B] [Algebra A B]
    [Module.Flat A B] [AddCommGroup M] [Module A M] [Module.Finite A M] [AddCommGroup N] [Module A N]
    [Module B N] [IsScalarTower A B N] (f : M →ₗ[A] N) (hf : IsBaseChange B f) (P : PrimeSpectrum B)
    (hP : P ∈ Module.freeLocus B N) :
    PrimeSpectrum.comap (algebraMap A B) P ∈ Module.freeLocus A M := by
  set p : Ideal A := P.asIdeal.comap (algebraMap A B) with hp
  haveI : P.asIdeal.LiesOver p := ⟨rfl⟩
  letI : Algebra (Localization.AtPrime p) (Localization.AtPrime P.asIdeal) :=
    Localization.AtPrime.algebraOfLiesOver p P.asIdeal
  haveI hloc : IsLocalHom (algebraMap (Localization.AtPrime p) (Localization.AtPrime P.asIdeal)) := by
    rw [Localization.AtPrime.IsLiesOverAlgebra.algebraMap_eq (p := p) (P := P.asIdeal)]
    exact Localization.isLocalHom_localRingHom _ _ _ _
  rw [Module.mem_freeLocus_iff_tensor P (Localization.AtPrime P.asIdeal)] at hP
  haveI : IsLocalization.AtPrime (Localization.AtPrime p) (PrimeSpectrum.comap (algebraMap A B) P).asIdeal :=
    Localization.isLocalization
  rw [Module.mem_freeLocus_iff_tensor _ (Localization.AtPrime p)]
  let e1 := AlgebraTensorModule.cancelBaseChange A (Localization.AtPrime p) (Localization.AtPrime P.asIdeal)
    (Localization.AtPrime P.asIdeal) M
  let e2 := AlgebraTensorModule.cancelBaseChange A B (Localization.AtPrime P.asIdeal)
    (Localization.AtPrime P.asIdeal) M
  let e3 : Localization.AtPrime P.asIdeal ⊗[B] (B ⊗[A] M) ≃ₗ[Localization.AtPrime P.asIdeal]
      Localization.AtPrime P.asIdeal ⊗[B] N :=
    AlgebraTensorModule.congr (LinearEquiv.refl _ _) hf.equiv
  have : Module.Free (Localization.AtPrime P.asIdeal)
      (Localization.AtPrime P.asIdeal ⊗[Localization.AtPrime p] (Localization.AtPrime p ⊗[A] M)) :=
    Module.Free.of_equiv ((e3.symm.trans e2).trans e1.symm)
  exact (FieldCriterion.free_of_free_baseChange_of_isLocalHom (R := Localization.AtPrime p)
    (S := Localization.AtPrime P.asIdeal) (Localization.AtPrime p ⊗[A] M)).1

end Foliation.AllRanks.Global.LocalGoodness
