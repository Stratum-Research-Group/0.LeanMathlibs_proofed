import Foliation.Curves.LocalToGlobal.KummerRingPackage
import Foliation.Compat.Algebra.KrullDimAndTrdeg

universe u

namespace Foliation.Curves.LocalToGlobal

open IsLocalRing LocalToGlobal

theorem isIntegral_iff_of_ringEquiv_injective {R R' A B : Type*} [CommRing R] [CommRing R'] [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R' B] (e : R ≃+* R') (ψ : A →+* B) (hψ : Function.Injective ψ)
    (h : (algebraMap R' B).comp (e : R →+* R') = ψ.comp (algebraMap R A)) (x : A) :
    IsIntegral R x ↔ IsIntegral R' (ψ x) := by
  constructor
  · exact IsIntegral.map_of_comp_eq (e : R →+* R') ψ h
  · rintro ⟨p, hp, hpx⟩
    refine ⟨p.map (e.symm : R' →+* R), hp.map _, hψ ?_⟩
    have h2 : ψ.comp (algebraMap R A) = (algebraMap R' B).comp (e : R →+* R') := h.symm
    have h3 : (e : R →+* R').comp (e.symm : R' →+* R) = RingHom.id R' := by ext z; simp
    rw [map_zero, Polynomial.hom_eval₂, h2, Polynomial.eval₂_map, RingHom.comp_assoc, h3, RingHom.comp_id]
    exact hpx

section State

variable {k K : Type u} [Field k] [CharZero k] [Field K] [Algebra k K] (O : Subalgebra k K)
  {D : Derivation k K K} {l fπ : K} {L : Type u} [Field L] [Algebra K L] [Algebra k L] [IsScalarTower k K L]
  (P : KummerCoverData k K O D l fπ L)

theorem kummerIntegralClosure_noetherian_normal_dim [IsNoetherianRing O] [IsIntegrallyClosed O]
    (hfrac : ∀ x : K, ∃ a ∈ O, ∃ b ∈ O, b ≠ 0 ∧ x = a / b) :
    IsNoetherianRing (kummerIntegralClosure K (O.map (IsScalarTower.toAlgHom k K L)) P.roots) ∧
      IsIntegrallyClosed (kummerIntegralClosure K (O.map (IsScalarTower.toAlgHom k K L)) P.roots) ∧
      ringKrullDim (kummerIntegralClosure K (O.map (IsScalarTower.toAlgHom k K L)) P.roots) = ringKrullDim O := by
  classical
  haveI : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  let F := IntermediateField.adjoin K (Set.range P.roots)
  haveI : IsFractionRing O K := IsFractionRing.of_field (R := O) (K := K) (fun z => by
    obtain ⟨a, ha, b, hb, -, rfl⟩ := hfrac z
    exact ⟨⟨a, ha⟩, ⟨b, hb⟩, rfl⟩)
  haveI : FiniteDimensional K F := IntermediateField.finiteDimensional_adjoin (fun x hx => by
    obtain ⟨i, rfl⟩ := hx
    obtain ⟨g, -, hg⟩ := P.roots_pow_mem i
    refine IsIntegral.of_pow (by have := P.one_le_exponent; omega : 0 < P.exponent) ?_
    rw [hg]; exact isIntegral_algebraMap)
  haveI : Algebra.IsIntegral K F := Algebra.IsIntegral.of_finite K F
  haveI : Algebra.IsSeparable K F := Algebra.IsSeparable.of_integral K F
  haveI hnoeth := integralClosure.isNoetherianRing (A := O) (K := K) F
  haveI hic := integralClosure.isIntegrallyClosedOfFiniteExtension (R := O) K (L := F)
  let e0 : O ≃+* O.map (IsScalarTower.toAlgHom k K L) :=
    (Subalgebra.equivMapOfInjective O (IsScalarTower.toAlgHom k K L) (algebraMap K L).injective).toRingEquiv
  have hI : ∀ z : F, IsIntegral O z ↔ IsIntegral (O.map (IsScalarTower.toAlgHom k K L)) (z : L) := fun z =>
    isIntegral_iff_of_ringEquiv_injective e0 F.val.toRingHom Subtype.val_injective (by ext a; rfl) z
  let φ : integralClosure O F ≃+* kummerIntegralClosure K (O.map (IsScalarTower.toAlgHom k K L)) P.roots :=
    { toFun := fun z => ⟨((z : F) : L), mem_kummerIntegralClosure.mpr ⟨(z : F).2, (hI z).mp z.2⟩⟩
      invFun := fun y => ⟨⟨y, (mem_kummerIntegralClosure.mp y.2).1⟩, (hI _).mpr (mem_kummerIntegralClosure.mp y.2).2⟩
      left_inv := fun z => rfl
      right_inv := fun y => rfl
      map_mul' := fun _ _ => rfl
      map_add' := fun _ _ => rfl }
  let C := integralClosure O F
  letI : CommRing O := O.toCommRing
  letI : CommRing C := C.toCommRing
  let aOC : Algebra O C := C.algebra
  letI : Algebra O C := aOC
  letI : SMul O C := aOC.toSMul
  letI : Module O C := aOC.toModule
  letI : Algebra.IsIntegral O C := integralClosure.algebraIsIntegral
  haveI : FaithfulSMul O C := (faithfulSMul_iff_algebraMap_injective O C).mpr (by
    intro a b hab
    have := congrArg (fun z : integralClosure O F => ((z : F) : L)) hab
    change algebraMap K L (a : K) = algebraMap K L (b : K) at this
    exact Subtype.val_injective ((algebraMap K L).injective this))
  refine ⟨isNoetherianRing_of_ringEquiv _ φ, IsIntegrallyClosed.of_equiv φ, ?_⟩
  rw [← ringKrullDim_eq_of_ringEquiv φ]
  exact Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.DimensionFormula.ringKrullDim_eq_of_isIntegral O C

end State

end Foliation.Curves.LocalToGlobal
