import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GRingsOfFiniteType.RegularFiberQuotient
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.NormalizedBlowupComposition.RegularFlatClosedFiber
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusFinitenessComparison.QuasiExcellentComparison
open IsLocalRing TensorProduct

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.GRingBaseChange.RegularFiberBaseChange

open Desingularization.LogResolution.ExistenceOfResolution Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.GeometricallyRegularFibers Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CohenStructureAndGRings

theorem essFiniteType_residueField {B R : Type u} [CommRing B] [CommRing R] [Algebra B R] [Algebra.EssFiniteType B R]
    (r : Ideal R) [r.IsPrime] :
    letI := (Ideal.ResidueField.map (r.comap (algebraMap B R)) r (algebraMap B R) rfl).toAlgebra
    (⊤ : IntermediateField (r.comap (algebraMap B R)).ResidueField r.ResidueField).FG := by
  letI := (Ideal.ResidueField.map (r.comap (algebraMap B R)) r (algebraMap B R) rfl).toAlgebra
  haveI : IsScalarTower B (r.comap (algebraMap B R)).ResidueField r.ResidueField :=
    IsScalarTower.of_algebraMap_eq (fun b => by
      change _ = Ideal.ResidueField.map _ r (algebraMap B R) rfl _
      rw [Ideal.ResidueField.map_algebraMap, ← IsScalarTower.algebraMap_apply])
  haveI : Algebra.EssFiniteType B r.ResidueField := Algebra.EssFiniteType.comp B R r.ResidueField
  rw [IntermediateField.fg_top_iff]
  exact Algebra.EssFiniteType.of_comp B _ _

noncomputable def baseChangeFiberEquiv (B R C L : Type u) [CommRing B] [CommRing R] [CommRing C] [CommRing L]
    [Algebra B R] [Algebra B C] [Algebra R L] [Algebra B L] [IsScalarTower B R L] :
    (R ⊗[B] C) ⊗[R] L ≃+* C ⊗[B] L :=
  (Algebra.TensorProduct.comm R (R ⊗[B] C) L).toRingEquiv.trans
    ((Algebra.TensorProduct.cancelBaseChange B R R L C).toRingEquiv.trans
      (Algebra.TensorProduct.comm B L C).toRingEquiv)

theorem isRegularLocalRing_localization_tensorProduct {B R C : Type u} [CommRing B] [CommRing R] [CommRing C] [Algebra B R] [Algebra B C]
    [Algebra.EssFiniteType B R] [IsNoetherianRing R] (hBC : IsRegularAlgebra B C)
    (hR : ∀ (r : Ideal R) [r.IsPrime], IsRegularLocalRing (Localization.AtPrime r))
    [IsNoetherianRing (R ⊗[B] C)] (s : Ideal (R ⊗[B] C)) [s.IsPrime] :
    IsRegularLocalRing (Localization.AtPrime s) := by
  let r : Ideal R := s.comap (algebraMap R (R ⊗[B] C))
  let c : Ideal B := r.comap (algebraMap B R)
  letI := (Ideal.ResidueField.map c r (algebraMap B R) rfl).toAlgebra
  haveI : IsScalarTower B c.ResidueField r.ResidueField :=
    IsScalarTower.of_algebraMap_eq (fun b => by
      change _ = Ideal.ResidueField.map _ r (algebraMap B R) rfl _
      rw [Ideal.ResidueField.map_algebraMap, ← IsScalarTower.algebraMap_apply])
  have hfg := essFiniteType_residueField (B := B) r
  obtain ⟨_, hreg⟩ := hBC.2 c r.ResidueField hfg
  have hfib : IsRegularFiber R (R ⊗[B] C) r := fun Q _ =>
    QuasiExcellentResolution.QuasiExcellentComparison.isRegularLocalRing_localization_of_ringEquiv (baseChangeFiberEquiv B R C r.ResidueField).symm hreg Q
  have hq := isRegularLocalRing_quotient_of_isRegularFiber r s rfl hfib
  letI : Algebra (Localization.AtPrime r) (Localization.AtPrime s) :=
    (Localization.localRingHom r s (algebraMap R (R ⊗[B] C)) rfl).toAlgebra
  haveI : IsLocalHom (algebraMap (Localization.AtPrime r) (Localization.AtPrime s)) :=
    Localization.isLocalHom_localRingHom _ _ _ _
  have hflR : (algebraMap R (R ⊗[B] C)).Flat := by
    haveI := hBC.1
    exact RingHom.flat_algebraMap_iff.mpr inferInstance
  haveI : Module.Flat (Localization.AtPrime r) (Localization.AtPrime s) :=
    RingHom.Flat.localRingHom hflR s r rfl
  have hI : (maximalIdeal (Localization.AtPrime r)).map
        (algebraMap (Localization.AtPrime r) (Localization.AtPrime s)) =
      r.map ((algebraMap (R ⊗[B] C) (Localization.AtPrime s)).comp (algebraMap R (R ⊗[B] C))) := by
    rw [← Localization.AtPrime.map_eq_maximalIdeal, Ideal.map_map]
    congr 1
    ext x
    exact Localization.localRingHom_to_map r s (algebraMap R (R ⊗[B] C)) rfl x
  haveI := hq
  have hcl : IsRegularLocalRing (Localization.AtPrime s ⧸ (maximalIdeal (Localization.AtPrime r)).map
      (algebraMap (Localization.AtPrime r) (Localization.AtPrime s))) :=
    IsRegularLocalRing.of_ringEquiv (Ideal.quotEquivOfEq hI.symm)
  exact (Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.regularIffOfFlatRegularClosedFiber (Localization.AtPrime r) (Localization.AtPrime s) hcl).mp (hR r)

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.GRingBaseChange.RegularFiberBaseChange
