import Desingularization.FunctorialResolution.GroupoidSmoothness.SeparableFieldExtensions
import Desingularization.FunctorialResolution.GroupoidSmoothness.SeparabilityOfProducts
import Desingularization.FunctorialResolution.GroupoidSmoothness.GroupoidPoints
open scoped TensorProduct

universe u

namespace Desingularization.FunctorialResolution.GroupoidSmoothness

noncomputable section

section

variable {R F : Type u} [CommRing R] [IsDomain R] [Field F] [Algebra R F] [IsFractionRing R F]

theorem isReduced_of_isSeparableOver_fractionField {D K' : Type u} [CommRing D] [Algebra R D] [Field K']
    [Algebra F K'] [FiniteDimensional F K'] [Algebra R K'] [IsScalarTower R F K']
    (h : IsSeparableOver R D) : IsReduced (D ⊗[R] K') := by
  let e : FractionRing R ≃ₐ[R] F :=
    IsLocalization.algEquiv (nonZeroDivisors R) (FractionRing R) F
  letI : Algebra (FractionRing R) F := e.toRingHom.toAlgebra
  letI : Algebra (FractionRing R) K' := ((algebraMap F K').comp e.toRingHom).toAlgebra
  haveI : IsScalarTower (FractionRing R) F K' := IsScalarTower.of_algebraMap_eq' rfl
  haveI : Module.Finite (FractionRing R) F :=
    RingHom.Finite.of_surjective e.toRingHom e.surjective
  haveI : FiniteDimensional (FractionRing R) K' := Module.Finite.trans F K'
  have key := h.2 K'
  have heq : ((algebraMap (FractionRing R) K').comp
      (algebraMap R (FractionRing R))).toAlgebra = ‹Algebra R K'› := by
    apply Algebra.algebra_ext
    intro r
    show algebraMap F K' (e (algebraMap R (FractionRing R) r)) = algebraMap R K' r
    rw [e.commutes, ← IsScalarTower.algebraMap_apply]
  exact heq ▸ key

theorem isSeparableOver_of_fractionField {D : Type u} [CommRing D] [Algebra R D]
    (hinj : Function.Injective (algebraMap R D))
    (h : ∀ (K' : Type u) [Field K'] [Algebra F K'] [FiniteDimensional F K'] [Algebra R K']
      [IsScalarTower R F K'], IsReduced (D ⊗[R] K')) : IsSeparableOver R D := by
  refine ⟨hinj, fun K' _ _ _ => ?_⟩
  let e : F ≃ₐ[R] FractionRing R :=
    IsLocalization.algEquiv (nonZeroDivisors R) F (FractionRing R)
  letI : Algebra R K' :=
    ((algebraMap (FractionRing R) K').comp (algebraMap R (FractionRing R))).toAlgebra
  letI : Algebra F (FractionRing R) := e.toRingHom.toAlgebra
  letI : Algebra F K' := ((algebraMap (FractionRing R) K').comp e.toRingHom).toAlgebra
  haveI : IsScalarTower F (FractionRing R) K' := IsScalarTower.of_algebraMap_eq' rfl
  haveI : Module.Finite F (FractionRing R) :=
    RingHom.Finite.of_surjective e.toRingHom e.surjective
  haveI : FiniteDimensional F K' := Module.Finite.trans (FractionRing R) K'
  haveI : IsScalarTower R F K' := IsScalarTower.of_algebraMap_eq fun r => by
    show algebraMap (FractionRing R) K' (algebraMap R (FractionRing R) r) =
      algebraMap (FractionRing R) K' (e (algebraMap R F r))
    rw [e.commutes]
  exact h K'

theorem isSeparableOver_iff_fractionField {D : Type u} [CommRing D] [Algebra R D] [Algebra F D]
    [IsScalarTower R F D] : IsSeparableOver R D ↔ IsSeparableOver F D := by
  constructor
  · intro h
    haveI : Nontrivial D := h.1.nontrivial
    refine ⟨(algebraMap F D).injective, fun K' _ _ _ => ?_⟩
    letI : Algebra F K' :=
      ((algebraMap (FractionRing F) K').comp (algebraMap F (FractionRing F))).toAlgebra
    haveI : IsScalarTower F (FractionRing F) K' := IsScalarTower.of_algebraMap_eq' rfl
    haveI : Module.Finite F (FractionRing F) :=
      Module.Finite.equiv (FractionRing.algEquiv F F).symm.toLinearEquiv
    haveI : FiniteDimensional F K' := Module.Finite.trans (FractionRing F) K'
    letI : Algebra R K' := ((algebraMap F K').comp (algebraMap R F)).toAlgebra
    haveI : IsScalarTower R F K' := IsScalarTower.of_algebraMap_eq' rfl
    have : IsReduced (D ⊗[R] K') := isReduced_of_isSeparableOver_fractionField (F := F) h
    let e := IsLocalization.algebraTensorEquiv (nonZeroDivisors R) F D K'
    exact isReduced_of_injective e.toAlgHom e.injective
  · intro h
    have hinj : Function.Injective (algebraMap R D) := by
      rw [IsScalarTower.algebraMap_eq R F D, RingHom.coe_comp]
      exact h.1.comp (IsFractionRing.injective R F)
    refine isSeparableOver_of_fractionField (F := F) hinj fun K' _ _ _ _ _ => ?_
    have : IsReduced (D ⊗[F] K') := isReduced_tensor_finite_of_isSeparableOver h
    let e := IsLocalization.algebraTensorEquiv (nonZeroDivisors R) F D K'
    exact isReduced_of_injective e.symm.toAlgHom e.symm.injective

theorem isSeparableOver_trans_fractionField {L M : Type u} [Field L] [Field M] [Algebra R L] [Algebra F L]
    [IsScalarTower R F L] [Algebra L M] [Algebra R M] [Algebra F M] [IsScalarTower F L M]
    [IsScalarTower R F M] [Algebra.EssFiniteType L M] (h1 : IsSeparableOver R L) (h2 : IsSeparableOver L M) :
    IsSeparableOver R M :=
  (isSeparableOver_iff_fractionField (F := F)).2 (isSeparableOver_trans ((isSeparableOver_iff_fractionField (F := F)).1 h1) h2)

end

theorem algebraMap_toAlgebra_eq {A B : Type*} [CommRing A] [CommRing B] [Algebra A B] :
    (algebraMap A B).toAlgebra = ‹Algebra A B› :=
  Algebra.algebra_ext _ _ fun _ => rfl

theorem isSeparableHom_algebraMap_iff {R D : Type u} [CommRing R] [IsDomain R] [CommRing D]
    [Algebra R D] : IsSeparableHom (algebraMap R D) ↔ IsSeparableOver R D := by
  unfold IsSeparableHom
  rw [algebraMap_toAlgebra_eq]

theorem isSeparableHom_comp {R F L M : Type u} [CommRing R] [IsDomain R] [Field F] [Algebra R F]
    [IsFractionRing R F] [Field L] [Field M] (φ : R →+* L) (φF : F →+* L)
    (hφ : φF.comp (algebraMap R F) = φ) (ψ : L →+* M) (h1 : IsSeparableHom φ) (h2 : IsSeparableHom ψ)
    (hE : letI := ψ.toAlgebra; Algebra.EssFiniteType L M) : IsSeparableHom (ψ.comp φ) := by
  letI : Algebra R L := φ.toAlgebra
  letI : Algebra F L := φF.toAlgebra
  letI : Algebra L M := ψ.toAlgebra
  letI : Algebra F M := (ψ.comp φF).toAlgebra
  letI : Algebra R M := (ψ.comp φ).toAlgebra
  haveI := hE
  haveI : IsScalarTower R F L := IsScalarTower.of_algebraMap_eq fun r => by
    show φ r = φF (algebraMap R F r)
    rw [← hφ]; rfl
  haveI : IsScalarTower F L M := IsScalarTower.of_algebraMap_eq' rfl
  haveI : IsScalarTower R F M := IsScalarTower.of_algebraMap_eq fun r => by
    show ψ (φ r) = ψ (φF (algebraMap R F r))
    rw [← hφ]; rfl
  exact isSeparableOver_trans_fractionField (F := F) h1 h2

theorem isSeparableHom_of_comp_injective {R D M : Type u} [CommRing R] [IsDomain R] [CommRing D]
    [CommRing M] (θ : R →+* D) (j : D →+* M) (hj : Function.Injective j)
    (h : IsSeparableHom (j.comp θ)) : IsSeparableHom θ := by
  letI : Algebra R D := θ.toAlgebra
  letI : Algebra R M := (j.comp θ).toAlgebra
  let g : D →ₐ[R] M := { j with commutes' := fun _ => rfl }
  exact isSeparableOver_of_injective R g hj (fun a b hab => h.1 (congrArg j hab)) h

section

variable {F A B : Type u} [Field F] [Field A] [Field B] [Algebra F A] [Algebra F B]
  [Algebra.EssFiniteType F B]

theorem isReduced_tensor_of_isSeparableOver_right (h : IsSeparableOver F B) : IsReduced (A ⊗[F] B) := by
  have : IsReduced (B ⊗[F] A) := isReduced_tensor_of_isSeparableOver h
  exact isReduced_of_injective (Algebra.TensorProduct.comm F A B).toAlgHom
    (Algebra.TensorProduct.comm F A B).injective

theorem isSeparableOver_tensor_left (h : IsSeparableOver F B) : IsSeparableOver A (A ⊗[F] B) := by
  refine ⟨Algebra.TensorProduct.includeLeft_injective (S := F) (algebraMap F B).injective,
    fun K' _ _ _ => ?_⟩
  letI : Algebra A K' :=
    ((algebraMap (FractionRing A) K').comp (algebraMap A (FractionRing A))).toAlgebra
  letI : Algebra F K' := ((algebraMap A K').comp (algebraMap F A)).toAlgebra
  haveI : IsScalarTower F A K' := IsScalarTower.of_algebraMap_eq' rfl
  have : IsReduced (B ⊗[F] K') := isReduced_tensor_of_isSeparableOver h
  let e : (A ⊗[F] B) ⊗[A] K' ≃+* B ⊗[F] K' :=
    (Algebra.TensorProduct.comm A (A ⊗[F] B) K').toRingEquiv.trans
      ((Algebra.TensorProduct.cancelBaseChange F A K' K' B).toRingEquiv.trans
        (Algebra.TensorProduct.comm F K' B).toRingEquiv)
  exact isReduced_of_injective e.toRingHom e.injective

end

theorem isSeparableHom_quotient_minimalPrime_comp {R F A D : Type u} [CommRing R] [IsDomain R] [Field F] [Algebra R F]
    [IsFractionRing R F] [Field A] [CommRing D] [IsReduced D] [Algebra A D]
    [Algebra.EssFiniteType A D] (φ : R →+* A) (φF : F →+* A)
    (hφ : φF.comp (algebraMap R F) = φ) (h1 : IsSeparableHom φ) (hD : IsSeparableOver A D)
    {Q : Ideal D} (hQ : Q ∈ minimalPrimes D) :
    IsSeparableHom ((Ideal.Quotient.mk Q).comp ((algebraMap A D).comp φ)) := by
  haveI : Q.IsPrime := hQ.1.1
  have hq : IsSeparableOver A (D ⧸ Q) :=
    isSeparableOver_quotient_of_mem_minimalPrimes A hQ (algebraMap A (D ⧸ Q)).injective hD
  have hM : IsSeparableOver A (FractionRing (D ⧸ Q)) :=
    isSeparableOver_localization A _ (algebraMap A _).injective hq
  refine isSeparableHom_of_comp_injective _ (algebraMap (D ⧸ Q) (FractionRing (D ⧸ Q)))
    (IsFractionRing.injective _ _) ?_
  have hψ : IsSeparableHom (algebraMap A (FractionRing (D ⧸ Q))) := isSeparableHom_algebraMap_iff.2 hM
  have hE : letI := (algebraMap A (FractionRing (D ⧸ Q))).toAlgebra
      Algebra.EssFiniteType A (FractionRing (D ⧸ Q)) := by
    rw [algebraMap_toAlgebra_eq]; infer_instance
  have key := isSeparableHom_comp (F := F) φ φF hφ _ h1 hψ hE
  have heq : (algebraMap (D ⧸ Q) (FractionRing (D ⧸ Q))).comp
      ((Ideal.Quotient.mk Q).comp ((algebraMap A D).comp φ)) =
      (algebraMap A (FractionRing (D ⧸ Q))).comp φ := by
    ext r
    exact (IsScalarTower.algebraMap_apply A (D ⧸ Q) (FractionRing (D ⧸ Q)) (φ r)).symm
  rw [heq]
  exact key

section

variable {R F L L' : Type u} [CommRing R] [IsDomain R] [Field F] [Algebra R F]
  [IsFractionRing R F] [Field L] [Field L']

theorem separable_tensor_of_pairs_general (sL tL : R →+* L) (sL' tL' : R →+* L') (sF tF : F →+* L) (sF' tF' : F →+* L')
    (hsL : IsSeparableHom sL) (htL : IsSeparableHom tL) (hsL' : IsSeparableHom sL') (htL' : IsSeparableHom tL')
    (hs : sF.comp (algebraMap R F) = sL) (ht : tF.comp (algebraMap R F) = tL)
    (hs' : sF'.comp (algebraMap R F) = sL') (ht' : tF'.comp (algebraMap R F) = tL')
    (hfinL : letI := tF.toAlgebra; Algebra.EssFiniteType F L)
    (hfinL' : letI := sF'.toAlgebra; Algebra.EssFiniteType F L') :
    letI : Algebra F L := tF.toAlgebra
    letI : Algebra F L' := sF'.toAlgebra
    IsReduced (L ⊗[F] L') ∧ ∀ Q ∈ minimalPrimes (L ⊗[F] L'),
      IsSeparableHom ((Ideal.Quotient.mk Q).comp
        ((Algebra.TensorProduct.includeLeftRingHom : L →+* L ⊗[F] L').comp sL)) ∧
      IsSeparableHom ((Ideal.Quotient.mk Q).comp
        ((Algebra.TensorProduct.includeRight : L' →ₐ[F] L ⊗[F] L').toRingHom.comp tL')) := by
  letI : Algebra F L := tF.toAlgebra
  letI : Algebra F L' := sF'.toAlgebra
  haveI := hfinL
  haveI := hfinL'
  have hL'F : IsSeparableOver F L' := by
    letI : Algebra R L' := sL'.toAlgebra
    haveI : IsScalarTower R F L' := IsScalarTower.of_algebraMap_eq fun r => by
      show sL' r = sF' (algebraMap R F r)
      rw [← hs']; rfl
    exact (isSeparableOver_iff_fractionField (F := F)).1 hsL'
  have hLF : IsSeparableOver F L := by
    letI : Algebra R L := tL.toAlgebra
    haveI : IsScalarTower R F L := IsScalarTower.of_algebraMap_eq fun r => by
      show tL r = tF (algebraMap R F r)
      rw [← ht]; rfl
    exact (isSeparableOver_iff_fractionField (F := F)).1 htL
  haveI hred : IsReduced (L ⊗[F] L') := isReduced_tensor_of_isSeparableOver_right hL'F
  refine ⟨hred, fun Q hQ => ⟨?_, ?_⟩⟩
  · exact isSeparableHom_quotient_minimalPrime_comp (F := F) sL sF hs hsL (isSeparableOver_tensor_left hL'F) hQ
  · letI : Algebra L' (L ⊗[F] L') :=
      (Algebra.TensorProduct.includeRight : L' →ₐ[F] L ⊗[F] L').toRingHom.toAlgebra
    let e : (L ⊗[F] L') ≃ₐ[L'] L' ⊗[F] L :=
      AlgEquiv.ofRingEquiv (f := (Algebra.TensorProduct.comm F L L').toRingEquiv) fun x => by
        show Algebra.TensorProduct.comm F L L' (1 ⊗ₜ x) = x ⊗ₜ 1
        simp
    haveI : Algebra.EssFiniteType L' (L ⊗[F] L') :=
      (Algebra.EssFiniteType.iff_of_algEquiv e).2 inferInstance
    haveI : Nontrivial (L ⊗[F] L') :=
      (Algebra.TensorProduct.includeLeft_injective (S := F) (A := L)
        (algebraMap F L').injective).nontrivial
    have hW : IsSeparableOver L' (L ⊗[F] L') :=
      isSeparableOver_of_injective L' e.toAlgHom e.injective (algebraMap L' _).injective
        (isSeparableOver_tensor_left hLF)
    exact isSeparableHom_quotient_minimalPrime_comp (F := F) tL' tF' ht' htL' hW hQ

theorem separable_tensor_of_pairs (sL tL : R →+* L) (sL' tL' : R →+* L')
    (hsL : IsSeparableHom sL) (htL : IsSeparableHom tL) (hsL' : IsSeparableHom sL') (htL' : IsSeparableHom tL')
    (hfinL : letI := tL.toAlgebra; Algebra.EssFiniteType R L)
    (hfinL' : letI := sL'.toAlgebra; Algebra.EssFiniteType R L') :
    letI : Algebra (FractionRing R) L :=
      (IsFractionRing.lift (K := FractionRing R) (g := tL) htL.1).toAlgebra
    letI : Algebra (FractionRing R) L' :=
      (IsFractionRing.lift (K := FractionRing R) (g := sL') hsL'.1).toAlgebra
    IsReduced (L ⊗[FractionRing R] L') ∧ ∀ Q ∈ minimalPrimes (L ⊗[FractionRing R] L'),
      IsSeparableHom ((Ideal.Quotient.mk Q).comp
        ((Algebra.TensorProduct.includeLeftRingHom : L →+* L ⊗[FractionRing R] L').comp sL)) ∧
      IsSeparableHom ((Ideal.Quotient.mk Q).comp
        ((Algebra.TensorProduct.includeRight :
          L' →ₐ[FractionRing R] L ⊗[FractionRing R] L').toRingHom.comp tL')) := by
  have hlift : ∀ {K : Type u} [Field K] (g : R →+* K) (hg : Function.Injective g),
      (IsFractionRing.lift (K := FractionRing R) hg).comp (algebraMap R (FractionRing R)) = g :=
    fun g hg => RingHom.ext fun r => IsFractionRing.lift_algebraMap hg r
  have hfin : ∀ {K : Type u} [Field K] (g : R →+* K) (hg : Function.Injective g),
      (letI := g.toAlgebra; Algebra.EssFiniteType R K) →
      letI := (IsFractionRing.lift (K := FractionRing R) hg).toAlgebra
      Algebra.EssFiniteType (FractionRing R) K := by
    intro K _ g hg hK
    letI : Algebra R K := g.toAlgebra
    letI : Algebra (FractionRing R) K :=
      (IsFractionRing.lift (K := FractionRing R) hg).toAlgebra
    haveI : IsScalarTower R (FractionRing R) K := IsScalarTower.of_algebraMap_eq fun r =>
      (IsFractionRing.lift_algebraMap hg r).symm
    exact Algebra.EssFiniteType.of_comp R (FractionRing R) K
  exact separable_tensor_of_pairs_general (F := FractionRing R) sL tL sL' tL'
    (IsFractionRing.lift (K := FractionRing R) hsL.1)
    (IsFractionRing.lift (K := FractionRing R) htL.1)
    (IsFractionRing.lift (K := FractionRing R) hsL'.1)
    (IsFractionRing.lift (K := FractionRing R) htL'.1)
    hsL htL hsL' htL' (hlift sL hsL.1) (hlift tL htL.1) (hlift sL' hsL'.1) (hlift tL' htL'.1)
    (hfin tL htL.1 hfinL) (hfin sL' hsL'.1 hfinL')

end

end

end Desingularization.FunctorialResolution.GroupoidSmoothness
