import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntrinsicIdealTransfer.FlatTransfer
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntrinsicIdealTransfer.SmoothLocalization
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.ReducednessUnderSmoothMaps.SmoothAndEtaleAlgebras
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntrinsicIdealTransfer.Pushout
universe u

open TensorProduct
open scoped nonZeroDivisors

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntrinsicIdealTransfer.preservesIntrinsicSections_of_isPushout {R T A S : Type u} [CommRing R] [CommRing T] [CommRing A] [CommRing S]
    [Algebra R T] [Algebra R A] [Algebra A S] [Algebra T S] [Algebra R S] [IsScalarTower R A S]
    [IsScalarTower R T S] [Algebra.IsPushout R T A S] [IsNoetherianRing A] [IsReduced A]
    (hT : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntrinsicIdealTransfer.IsLocalizationOfSmooth (algebraMap R T)) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntrinsicIdealTransfer.PreservesIntrinsicSections (algebraMap A S) := by
  obtain ⟨C, _, g, h, M, hg, hM, hgh⟩ := hT
  letI : Algebra R C := g.toAlgebra
  letI : Algebra C T := h.toAlgebra
  haveI : IsScalarTower R C T := IsScalarTower.of_algebraMap_eq' hgh.symm
  haveI : Algebra.Smooth R C := hg
  haveI : IsLocalization M T := hM
  letI : Algebra C (A ⊗[R] C) := Algebra.TensorProduct.rightAlgebra
  let φ : A ⊗[R] C →ₐ[A] S := Algebra.TensorProduct.lift (Algebra.ofId A S)
    ((IsScalarTower.toAlgHom R T S).comp (IsScalarTower.toAlgHom R C T)) (fun _ _ => Commute.all _ _)
  have hφ : ∀ (a : A) (c : C), φ (a ⊗ₜ c) = algebraMap A S a * algebraMap T S (algebraMap C T c) := by
    intro a c
    rw [Algebra.TensorProduct.lift_tmul]
    rfl
  letI : Algebra (A ⊗[R] C) S := φ.toRingHom.toAlgebra
  letI : Algebra C S := ((algebraMap T S).comp (algebraMap C T)).toAlgebra
  haveI : IsScalarTower C T S := IsScalarTower.of_algebraMap_eq' rfl
  haveI : IsScalarTower A (A ⊗[R] C) S := IsScalarTower.of_algebraMap_eq fun a => by
    show algebraMap A S a = φ (a ⊗ₜ 1)
    rw [hφ, map_one, map_one, mul_one]
  haveI : IsScalarTower C (A ⊗[R] C) S := IsScalarTower.of_algebraMap_eq fun c => by
    show algebraMap T S (algebraMap C T c) = φ (1 ⊗ₜ c)
    rw [hφ, map_one, one_mul]
  haveI : IsScalarTower R (A ⊗[R] C) S := IsScalarTower.of_algebraMap_eq fun r => by
    show algebraMap R S r = φ (algebraMap R A r ⊗ₜ 1)
    rw [hφ, map_one, map_one, mul_one, ← IsScalarTower.algebraMap_apply]
  haveI hP : Algebra.IsPushout C T (A ⊗[R] C) S :=
    (Algebra.IsPushout.comp_iff R C A (A ⊗[R] C) (T := T) (T' := S)).1 inferInstance
  haveI : IsLocalization (Algebra.algebraMapSubmonoid (A ⊗[R] C) M) S :=
    (Algebra.isLocalization_iff_isPushout M T).2 hP.symm
  haveI : IsNoetherianRing (A ⊗[R] C) := Algebra.FiniteType.isNoetherianRing A _
  haveI : IsReduced (A ⊗[R] C) := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.ReducednessUnderSmoothMaps.isReduced_of_smooth_of_noetherian (A := A)
  rw [IsScalarTower.algebraMap_eq A (A ⊗[R] C) S]
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntrinsicIdealTransfer.PreservesIntrinsicSections.comp _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntrinsicIdealTransfer.preservesIntrinsicSections_of_smooth (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntrinsicIdealTransfer.preservesIntrinsicSections_of_isLocalization (Algebra.algebraMapSubmonoid (A ⊗[R] C) M))

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntrinsicIdealTransfer.Pushout
