import LargeCharacteristic.GenericRank
import LargeCharacteristic.Foundations.FiniteAlgebraRank

namespace LargeCharacteristic

open Polynomial
open scoped TensorProduct

variable {R : Type*} [CommRing R] [IsDomain R] [IsNoetherianRing R] {E : Type*} [CommRing E]
  [Algebra R E] [Module.Finite R E]

private theorem finiteAlgebraDVR_isDVR {T : R} (hT : T ≠ 0) [(Ideal.span {T}).IsPrime] :
    IsDiscreteValuationRing (Localization.AtPrime (Ideal.span {T})) := by
  have hmax : IsLocalRing.maximalIdeal (Localization.AtPrime (Ideal.span {T})) =
      Ideal.span {algebraMap R (Localization.AtPrime (Ideal.span {T})) T} := by
    rw [← IsLocalization.AtPrime.map_eq_maximalIdeal (Ideal.span {T})
      (Localization.AtPrime (Ideal.span {T})), Ideal.map_span, Set.image_singleton]
  have hinj : Function.Injective (algebraMap R (Localization.AtPrime (Ideal.span {T}))) :=
    IsLocalization.injective _ (Ideal.primeCompl_le_nonZeroDivisors (Ideal.span {T}))
  have hnf : ¬ IsField (Localization.AtPrime (Ideal.span {T})) := by
    intro hf
    have h0 := IsLocalRing.isField_iff_maximalIdeal_eq.mp hf
    rw [hmax, Ideal.span_singleton_eq_bot] at h0
    exact hT (hinj (by rw [h0, map_zero]))
  have : IsNoetherianRing (Localization.AtPrime (Ideal.span {T})) :=
    IsLocalization.isNoetherianRing (Ideal.span {T}).primeCompl _ inferInstance
  have hpr : (IsLocalRing.maximalIdeal (Localization.AtPrime (Ideal.span {T}))).IsPrincipal :=
    ⟨⟨_, hmax⟩⟩
  exact ((IsDiscreteValuationRing.TFAE _ hnf).out 1 5).mpr hpr

private theorem finiteAlgebraDVR_free {T : R} (hT : T ≠ 0) [(Ideal.span {T}).IsPrime]
    (hE : ∀ e : E, T • e = 0 → e = 0) :
    Module.Free (Localization.AtPrime (Ideal.span {T}))
      (Localization.AtPrime (Ideal.span {T}) ⊗[R] E) := by
  have := finiteAlgebraDVR_isDVR hT
  have hirr : Irreducible (algebraMap R (Localization.AtPrime (Ideal.span {T})) T) := by
    rw [IsDiscreteValuationRing.irreducible_iff_uniformizer,
      ← IsLocalization.AtPrime.map_eq_maximalIdeal (Ideal.span {T})
      (Localization.AtPrime (Ideal.span {T})), Ideal.map_span, Set.image_singleton]
  have key : ∀ z : Localization.AtPrime (Ideal.span {T}) ⊗[R] E,
      algebraMap R (Localization.AtPrime (Ideal.span {T})) T • z = 0 → z = 0 := by
    intro z hz
    obtain ⟨⟨e, s⟩, hs⟩ := IsLocalizedModule.surj (Ideal.span {T}).primeCompl
      (TensorProduct.mk R (Localization.AtPrime (Ideal.span {T})) E 1) z
    rw [Submonoid.smul_def] at hs
    have h1 : TensorProduct.mk R (Localization.AtPrime (Ideal.span {T})) E 1 (T • e) = 0 := by
      rw [LinearMap.map_smul, ← hs, smul_comm, ← algebraMap_smul
        (Localization.AtPrime (Ideal.span {T})) T z, hz, smul_zero]
    obtain ⟨c, hc⟩ := IsLocalizedModule.exists_of_eq (S := (Ideal.span {T}).primeCompl)
      (f := TensorProduct.mk R (Localization.AtPrime (Ideal.span {T})) E 1)
      (h1.trans (map_zero _).symm)
    rw [Submonoid.smul_def, Submonoid.smul_def, smul_zero, smul_comm] at hc
    have h2 : (c : R) • e = 0 := hE _ hc
    have h3 : ((c : R) * s) • z = 0 := by
      rw [mul_smul, hs, ← LinearMap.map_smul, h2, map_zero]
    have hu : IsUnit (algebraMap R (Localization.AtPrime (Ideal.span {T})) ((c : R) * s)) :=
      IsLocalization.map_units _ (c * s)
    rw [← algebraMap_smul (Localization.AtPrime (Ideal.span {T}))] at h3
    exact hu.smul_eq_zero.mp h3
  have hpow : ∀ (n : ℕ) (y : Localization.AtPrime (Ideal.span {T}) ⊗[R] E),
      (algebraMap R (Localization.AtPrime (Ideal.span {T})) T) ^ n • y = 0 → y = 0 := by
    intro n
    induction n with
    | zero => intro y hy; simpa using hy
    | succ n ih =>
      intro y hy
      rw [pow_succ, mul_smul] at hy
      exact key _ (ih _ hy)
  have : Module.IsTorsionFree (Localization.AtPrime (Ideal.span {T}))
      (Localization.AtPrime (Ideal.span {T}) ⊗[R] E) := by
    refine ⟨fun a ha z w hzw => ?_⟩
    have hzw' : a • z = a • w := hzw
    obtain ⟨n, u, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible ha.ne_zero hirr
    have h0 : ((u : Localization.AtPrime (Ideal.span {T})) *
        (algebraMap R (Localization.AtPrime (Ideal.span {T})) T) ^ n) • (z - w) = 0 := by
      rw [smul_sub, sub_eq_zero]
      exact hzw'
    rw [mul_smul, u.isUnit.smul_eq_zero] at h0
    exact sub_eq_zero.mp (hpow n _ h0)
  exact Module.free_of_finite_type_torsion_free'

private noncomputable def finiteAlgebraDVR_equiv (T : R) [(Ideal.span {T}).IsPrime] :
    (Ideal.span {T}).ResidueField ⊗[R ⧸ Ideal.span {T}]
        (E ⧸ (Ideal.span {T}).map (algebraMap R E)) ≃ₐ[(Ideal.span {T}).ResidueField]
      (Ideal.span {T}).ResidueField ⊗[Localization.AtPrime (Ideal.span {T})]
        (Localization.AtPrime (Ideal.span {T}) ⊗[R] E) :=
  (Algebra.TensorProduct.congr AlgEquiv.refl
    (Algebra.TensorProduct.quotIdealMapEquivQuotTensor E (Ideal.span {T}))).trans
    ((Algebra.TensorProduct.cancelBaseChange R (R ⧸ Ideal.span {T}) _ _ E).trans
      (Algebra.TensorProduct.cancelBaseChange R (Localization.AtPrime (Ideal.span {T})) _ _ E).symm)

private theorem finiteAlgebraDVR_equiv_tmul (T : R) [(Ideal.span {T}).IsPrime] (x : E) :
    finiteAlgebraDVR_equiv T ((1 : (Ideal.span {T}).ResidueField) ⊗ₜ[R ⧸ Ideal.span {T}]
      (Ideal.Quotient.mk _ x : E ⧸ (Ideal.span {T}).map (algebraMap R E))) =
      (1 : (Ideal.span {T}).ResidueField) ⊗ₜ ((1 : Localization.AtPrime (Ideal.span {T})) ⊗ₜ[R] x) := by
  simp [finiteAlgebraDVR_equiv, Algebra.TensorProduct.congr_apply]

private theorem finiteAlgebraDVR_charpoly_lmul {A M B : Type*} [CommRing A] [CommRing M]
    [Algebra A M] [Module.Finite A M] [Module.Free A M] [CommRing B] [Nontrivial B] [Algebra A B]
    (y : M) : (Algebra.lmul B (B ⊗[A] M) ((1 : B) ⊗ₜ y)).charpoly =
      (Algebra.lmul A M y).charpoly.map (algebraMap A B) := by
  rw [← LinearMap.charpoly_baseChange]
  congr 1
  refine LinearMap.ext fun z => ?_
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul k m => simp [Algebra.TensorProduct.tmul_mul_tmul]
  | add z₁ z₂ h₁ h₂ => simp only [map_add, h₁, h₂]

private theorem finiteAlgebraDVR_charpoly_lmul_congr {B S S' : Type*} [Field B] [CommRing S]
    [CommRing S'] [Algebra B S] [Algebra B S'] [FiniteDimensional B S] [FiniteDimensional B S']
    (Φ : S ≃ₐ[B] S') (a : S) :
    (Algebra.lmul B S a).charpoly = (Algebra.lmul B S' (Φ a)).charpoly := by
  rw [← LinearEquiv.charpoly_conj Φ.toLinearEquiv]
  congr 1
  refine LinearMap.ext fun z => ?_
  simp [LinearEquiv.conj_apply_apply]

theorem genericRank_quotient_span_singleton {T : R} (hT : T ≠ 0) [(Ideal.span {T}).IsPrime]
    (hE : ∀ e : E, T • e = 0 → e = 0) :
    genericRank (R ⧸ Ideal.span {T}) (E ⧸ (Ideal.span {T}).map (algebraMap R E)) =
      genericRank R E := by
  have := finiteAlgebraDVR_free hT hE
  have hinj : Function.Injective (algebraMap R (Localization.AtPrime (Ideal.span {T}))) :=
    IsLocalization.injective _ (Ideal.primeCompl_le_nonZeroDivisors (Ideal.span {T}))
  have : FaithfulSMul (R ⧸ Ideal.span {T}) (Ideal.span {T}).ResidueField :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr
      (Ideal.span {T}).injective_algebraMap_quotient_residueField
  rw [finiteAlgebraRank_genericRank_eq_finrank, ← (TensorProduct.isBaseChange
      (R ⧸ Ideal.span {T}) (E ⧸ (Ideal.span {T}).map (algebraMap R E))
      (Ideal.span {T}).ResidueField).finrank_eq,
    (finiteAlgebraDVR_equiv (E := E) T).toLinearEquiv.finrank_eq, Module.finrank_baseChange,
    ← finiteAlgebraRank_genericRank_eq_finrank, genericRank_baseChange hinj]

theorem genericCharpoly_quotient_span_singleton {T : R} (hT : T ≠ 0) [(Ideal.span {T}).IsPrime]
    (hE : ∀ e : E, T • e = 0 → e = 0)
    [Module.Finite (R ⧸ Ideal.span {T}) (E ⧸ (Ideal.span {T}).map (algebraMap R E))] (x : E)
    (P : R[X]) (hP : P.map (algebraMap R (FractionRing R)) = genericCharpoly R E x) :
    (P.map (Ideal.Quotient.mk (Ideal.span {T}))).map
        (algebraMap (R ⧸ Ideal.span {T}) (FractionRing (R ⧸ Ideal.span {T}))) =
      genericCharpoly (R ⧸ Ideal.span {T}) (E ⧸ (Ideal.span {T}).map (algebraMap R E))
        (Ideal.Quotient.mk _ x) := by
  have := finiteAlgebraDVR_free hT hE
  have hunit : ∀ y : (Ideal.span {T}).primeCompl, IsUnit (algebraMap R (FractionRing R) y) :=
    fun y => isUnit_iff_ne_zero.mpr ((map_ne_zero_iff _ (IsFractionRing.injective R
      (FractionRing R))).mpr (fun h => y.2 (h ▸ (Ideal.span {T}).zero_mem)))
  let ιA : Localization.AtPrime (Ideal.span {T}) →+* FractionRing R := IsLocalization.lift hunit
  let _ : Algebra (Localization.AtPrime (Ideal.span {T})) (FractionRing R) := ιA.toAlgebra
  have : IsScalarTower R (Localization.AtPrime (Ideal.span {T})) (FractionRing R) :=
    IsScalarTower.of_algebraMap_eq (fun r => (IsLocalization.lift_eq hunit r).symm)
  have hιA : Function.Injective
      (algebraMap (Localization.AtPrime (Ideal.span {T})) (FractionRing R)) := by
    rw [injective_iff_map_eq_zero]
    intro z hz
    obtain ⟨⟨r, s⟩, rfl⟩ := IsLocalization.mk'_surjective (Ideal.span {T}).primeCompl z
    change ιA _ = 0 at hz
    have h1 := congrArg ιA (IsLocalization.mk'_spec (Localization.AtPrime (Ideal.span {T})) r s)
    rw [map_mul, hz, zero_mul, IsLocalization.lift_eq] at h1
    have hr : r = 0 := IsFractionRing.injective R (FractionRing R) (by rw [← h1, map_zero])
    subst hr
    exact IsLocalization.mk'_zero _
  have hc : P.map (algebraMap R (Localization.AtPrime (Ideal.span {T}))) =
      (Algebra.lmul (Localization.AtPrime (Ideal.span {T}))
        (Localization.AtPrime (Ideal.span {T}) ⊗[R] E)
        ((1 : Localization.AtPrime (Ideal.span {T})) ⊗ₜ[R] x)).charpoly := by
    apply Polynomial.map_injective _ hιA
    rw [Polynomial.map_map, ← IsScalarTower.algebraMap_eq, hP,
      ← finiteAlgebraDVR_charpoly_lmul (B := FractionRing R)]
    unfold genericCharpoly
    rw [finiteAlgebraDVR_charpoly_lmul_congr (Algebra.TensorProduct.cancelBaseChange R
      (Localization.AtPrime (Ideal.span {T})) (FractionRing R) (FractionRing R) E).symm,
      Algebra.TensorProduct.cancelBaseChange_symm_tmul]
  have hinjκ := (Ideal.span {T}).injective_algebraMap_quotient_residueField
  let ιF : FractionRing (R ⧸ Ideal.span {T}) →+* (Ideal.span {T}).ResidueField :=
    IsFractionRing.lift hinjκ
  let _ : Algebra (FractionRing (R ⧸ Ideal.span {T})) (Ideal.span {T}).ResidueField :=
    ιF.toAlgebra
  have : IsScalarTower (R ⧸ Ideal.span {T}) (FractionRing (R ⧸ Ideal.span {T}))
      (Ideal.span {T}).ResidueField :=
    IsScalarTower.of_algebraMap_eq (fun r => (IsFractionRing.lift_algebraMap hinjκ r).symm)
  refine Polynomial.map_injective ιF ιF.injective ?_
  have lhs : ((P.map (Ideal.Quotient.mk (Ideal.span {T}))).map
      (algebraMap (R ⧸ Ideal.span {T}) (FractionRing (R ⧸ Ideal.span {T})))).map ιF =
      (Algebra.lmul (Localization.AtPrime (Ideal.span {T}))
        (Localization.AtPrime (Ideal.span {T}) ⊗[R] E)
        ((1 : Localization.AtPrime (Ideal.span {T})) ⊗ₜ[R] x)).charpoly.map
        (algebraMap (Localization.AtPrime (Ideal.span {T})) (Ideal.span {T}).ResidueField) := by
    rw [← hc, Polynomial.map_map, Polynomial.map_map, Polynomial.map_map]
    congr 1
    ext r
    simp only [RingHom.comp_apply]
    rw [show ιF (algebraMap (R ⧸ Ideal.span {T}) (FractionRing (R ⧸ Ideal.span {T}))
        (Ideal.Quotient.mk _ r)) = algebraMap (R ⧸ Ideal.span {T}) (Ideal.span {T}).ResidueField
        (Ideal.Quotient.mk _ r) from IsFractionRing.lift_algebraMap hinjκ _,
      Ideal.algebraMap_quotient_residueField_mk, IsScalarTower.algebraMap_apply R (Localization.AtPrime (Ideal.span {T}))
      (Ideal.span {T}).ResidueField]
  rw [lhs, ← finiteAlgebraDVR_charpoly_lmul (B := (Ideal.span {T}).ResidueField),
    ← finiteAlgebraDVR_equiv_tmul T x,
    ← finiteAlgebraDVR_charpoly_lmul_congr (finiteAlgebraDVR_equiv (E := E) T)]
  have hΦ := finiteAlgebraDVR_charpoly_lmul_congr (Algebra.TensorProduct.cancelBaseChange
    (R ⧸ Ideal.span {T}) (FractionRing (R ⧸ Ideal.span {T})) (Ideal.span {T}).ResidueField
    (Ideal.span {T}).ResidueField (E ⧸ (Ideal.span {T}).map (algebraMap R E)))
    ((1 : (Ideal.span {T}).ResidueField) ⊗ₜ ((1 : FractionRing (R ⧸ Ideal.span {T})) ⊗ₜ
      (Ideal.Quotient.mk _ x : E ⧸ (Ideal.span {T}).map (algebraMap R E))))
  rw [Algebra.TensorProduct.cancelBaseChange_tmul, one_smul] at hΦ
  rw [← hΦ, finiteAlgebraDVR_charpoly_lmul]
  rfl

end LargeCharacteristic
