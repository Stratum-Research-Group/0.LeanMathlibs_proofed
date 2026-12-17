import Mathlib

noncomputable section

namespace Foliation.AllRanks.Global.Stages

open TensorProduct

theorem flat_of_faithfullyFlat_tower {A C D : Type*} [CommRing A] [CommRing C] [CommRing D]
    [Algebra A C] [Algebra C D] [Algebra A D] [IsScalarTower A C D]
    [Module.Flat A D] [Module.FaithfullyFlat C D] : Module.Flat A C := by
  rw [Module.Flat.iff_lTensor_preserves_injective_linearMap]
  intro N P _ _ _ _ f hf
  have key : ∀ x : D ⊗[C] (C ⊗[A] N),
      TensorProduct.AlgebraTensorModule.cancelBaseChange A C D D P ((f.baseChange C).lTensor D x) =
        f.lTensor D (TensorProduct.AlgebraTensorModule.cancelBaseChange A C D D N x) := by
    intro x
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul d y =>
      induction y using TensorProduct.induction_on with
      | zero => simp
      | add y z hy hz => simp only [tmul_add, map_add, hy, hz]
      | tmul c n => simp
  have h1 : Function.Injective ((f.baseChange C).lTensor D) := by
    intro x y hxy
    have h2 := congrArg (TensorProduct.AlgebraTensorModule.cancelBaseChange A C D D P) hxy
    rw [key, key] at h2
    exact (TensorProduct.AlgebraTensorModule.cancelBaseChange A C D D N).injective
      (Module.Flat.lTensor_preserves_injective_linearMap f hf h2)
  have h3 : Function.Injective (f.baseChange C) :=
    (Module.FaithfullyFlat.lTensor_injective_iff_injective C D (f.baseChange C)).1 h1
  exact h3

theorem isEtaleAt_of_descent {A C D : Type*} [CommRing A] [CommRing C] [CommRing D]
    [Algebra A C] [Algebra C D] [Algebra A D] [IsScalarTower A C D]
    [Algebra.Etale C D] [Algebra.Etale A D] [Algebra.FinitePresentation A C]
    (P : Ideal C) [P.IsPrime] (Q : Ideal D) [Q.IsPrime] [Q.LiesOver P] :
    Algebra.IsEtaleAt A P := by
  let Cq := Localization.AtPrime P
  let Dq := Localization.AtPrime Q
  letI : Algebra Cq Dq := Localization.AtPrime.algebraOfLiesOver P Q
  have : IsScalarTower A Cq Dq := IsScalarTower.of_algebraMap_eq fun a => by
    rw [IsScalarTower.algebraMap_apply A D Dq, IsScalarTower.algebraMap_apply A C D,
      IsScalarTower.algebraMap_apply A C Cq, ← IsScalarTower.algebraMap_apply C Cq Dq,
      IsScalarTower.algebraMap_apply C D Dq]

  have : Algebra.FormallyEtale D Dq := Algebra.FormallyEtale.of_isLocalization Q.primeCompl
  have : Algebra.FormallyEtale A Dq := Algebra.FormallyEtale.comp A D Dq
  have : Algebra.FormallyEtale C Dq := Algebra.FormallyEtale.comp C D Dq
  have : Algebra.FormallyEtale Cq Dq := Algebra.FormallyEtale.localization_base P.primeCompl
  have : Module.Flat D Dq := IsLocalization.flat Dq Q.primeCompl
  have : Module.Flat C Dq := Module.Flat.trans C D Dq
  have : Module.Flat A Dq := Module.Flat.trans A D Dq
  have : Module.Flat Cq Dq := (Module.flat_iff_of_isLocalization Cq P.primeCompl Dq).2 inferInstance
  have : Module.FaithfullyFlat Cq Dq := Module.FaithfullyFlat.of_flat_of_isLocalHom
  have : Module.Flat A Cq := flat_of_faithfullyFlat_tower (D := Dq)

  have hU : Algebra.FormallyUnramified A Cq := by
    have e := KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale A Cq Dq
    have : Subsingleton (Dq ⊗[Cq] Ω[Cq⁄A]) := e.toEquiv.subsingleton
    exact ⟨(Module.FaithfullyFlat.subsingleton_tensorProduct_iff_right Cq Dq).1 this⟩

  let p := P.under A
  have : P.LiesOver p := ⟨rfl⟩
  let Rp := Localization.AtPrime p
  let Sp := Localization (Algebra.algebraMapSubmonoid C p.primeCompl)
  letI : Algebra Rp Cq := Localization.AtPrime.algebraOfLiesOver p P
  let f : Sp →ₐ[C] Cq := IsLocalization.liftAlgHom (M := Algebra.algebraMapSubmonoid C p.primeCompl)
        (f := Algebra.ofId _ _) (by
      rintro ⟨_, x, hx, rfl⟩
      simpa using! IsLocalization.map_units (M := P.primeCompl) Cq ⟨algebraMap _ _ x,
        by simp_all [P.over_def p]⟩)
  algebraize [f.toRingHom]
  have : IsScalarTower A Sp Cq := .to₁₃₄ _ C _ _
  have : IsScalarTower Rp Sp Cq := .of_algebraMap_eq' <| by
    apply IsLocalization.ringHom_ext p.primeCompl
    simp only [RingHom.comp_assoc, ← IsScalarTower.algebraMap_eq]
  have : IsLocalization (Algebra.algebraMapSubmonoid Sp P.primeCompl) Cq :=
    .isLocalization_of_submonoid_le _ _ (Algebra.algebraMapSubmonoid C p.primeCompl) _
    (by rintro _ ⟨x, hx, rfl⟩; simp_all [P.over_def p])
  have : Algebra.FinitePresentation Rp Sp := by
    have : Algebra.IsPushout A Rp C Sp :=
      .symm <| Algebra.isPushout_of_isLocalization p.primeCompl _ _ _
    exact .equiv (Algebra.IsPushout.equiv A Rp C Sp)
  have : Module.Flat Rp Cq := (Module.flat_iff_of_isLocalization Rp p.primeCompl Cq).2 inferInstance
  have : Algebra.FormallyUnramified Rp Cq := Algebra.FormallyUnramified.of_restrictScalars A Rp Cq
  have : Algebra.EssFiniteType C Cq := Algebra.EssFiniteType.of_isLocalization Cq P.primeCompl
  have : Algebra.EssFiniteType A Cq := Algebra.EssFiniteType.comp A C Cq
  have : Algebra.EssFiniteType Rp Cq := Algebra.EssFiniteType.of_comp A Rp Cq
  have : Algebra.FormallyEtale (IsLocalRing.ResidueField Rp)
      (IsLocalRing.ResidueField Rp ⊗[Rp] Cq) :=
    Algebra.FormallyEtale.of_formallyUnramified_of_field _ _
  have : Algebra.FormallySmooth Rp Cq :=
    Algebra.FormallySmooth.of_formallySmooth_residueField_tensor (R := Rp) (S := Cq) (P := Sp)
      (Algebra.algebraMapSubmonoid _ P.primeCompl)
  have : Algebra.FormallySmooth A Rp := Algebra.FormallySmooth.of_isLocalization p.primeCompl
  have : Algebra.FormallySmooth A Cq := Algebra.FormallySmooth.comp A Rp Cq
  exact Algebra.FormallyEtale.of_formallyUnramified_and_formallySmooth

theorem exists_etale_away_of_descent {A C D : Type*} [CommRing A] [CommRing C] [CommRing D]
    [Algebra A C] [Algebra C D] [Algebra A D] [IsScalarTower A C D]
    [Algebra.Etale C D] [Algebra.Etale A D] [Algebra.FinitePresentation A C]
    (P : Ideal C) [P.IsPrime] (Q : Ideal D) [Q.IsPrime] [Q.LiesOver P] :
    ∃ f ∉ P, Algebra.Etale A (Localization.Away f) := by
  have := isEtaleAt_of_descent (A := A) P Q
  exact Algebra.exists_etale_of_isEtaleAt P

end Foliation.AllRanks.Global.Stages
