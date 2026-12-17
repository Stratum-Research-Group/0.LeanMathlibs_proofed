import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.FlatnessAndRelativePerfection
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.AdicFormallyEtaleLifting.FrobeniusComap
universe u' u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts
namespace ToricRelativeFrobenius
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension

variable {p : ℕ} [Fact p.Prime]

noncomputable def relativeFrobenius (A : Type u') (B : Type u) [CommRing A] [CommRing B] [Algebra A B] [CharP A p] [CharP B p] :
    TensorProduct A (FrobeniusTwist p A) B →ₐ[A] FrobeniusTwist p B :=
  Algebra.TensorProduct.lift
    ({ toRingHom := (algebraMap A B : FrobeniusTwist p A →+* FrobeniusTwist p B),
       commutes' := fun a => by
         show algebraMap A B (frobenius A p (algebraMap A A a)) = frobenius B p (algebraMap A B a)
         simp [frobenius_def, map_pow] } : FrobeniusTwist p A →ₐ[A] FrobeniusTwist p B)
    ({ toRingHom := (frobenius B p : B →+* FrobeniusTwist p B),
       commutes' := fun a => rfl } : B →ₐ[A] FrobeniusTwist p B)
    (fun _ _ => Commute.all _ _)

theorem relativeFrobenius_tmul (A : Type u') (B : Type u) [CommRing A] [CommRing B] [Algebra A B] [CharP A p] [CharP B p]
    (x : FrobeniusTwist p A) (b : B) : (relativeFrobenius (p := p) A B (x ⊗ₜ[A] b) : B) = algebraMap A B x * b ^ p := by
  simp [relativeFrobenius, Algebra.TensorProduct.lift_tmul]
  rfl

theorem isRelativelyPerfect_of_formallyEtale (hER : EtaleRadicialAlgebraMapBijective.{max u' u} p) (A : Type u') (B : Type (max u' u))
    [CommRing A] [CommRing B] [Algebra A B] [CharP A p] [CharP B p] [IsNoetherianRing B] [Algebra.FormallyEtale A B]
    (hFA : (frobenius A p).FiniteType) (hFB : (frobenius B p).Finite) : IsRelativelyPerfect p A B := by
  let ρ : TensorProduct A (FrobeniusTwist p A) B →+* B := (relativeFrobenius (p := p) A B).toRingHom
  have hρ : ∀ (x : FrobeniusTwist p A) (b : B), ρ (x ⊗ₜ[A] b) = algebraMap A B x * b ^ p := relativeFrobenius_tmul A B
  let σ : B →+* TensorProduct A (FrobeniusTwist p A) B := (Algebra.TensorProduct.includeRight : B →ₐ[A] _).toRingHom
  have hσ : ∀ b, σ b = (1 : FrobeniusTwist p A) ⊗ₜ[A] b := fun _ => rfl
  have h1 : ρ.comp σ = frobenius B p := by
    ext b
    simp only [RingHom.comp_apply, hσ, hρ, frobenius_def]
    show algebraMap A B 1 * b ^ p = b ^ p
    rw [map_one, one_mul]
  have hC : CharP (TensorProduct A (FrobeniusTwist p A) B) p := ⟨fun n => ⟨fun h => (CharP.cast_eq_zero_iff B p n).mp
    (by simpa using congrArg ρ h), fun h => by rw [← map_natCast σ, (CharP.cast_eq_zero_iff B p n).mpr h, map_zero]⟩⟩
  have h2 : σ.comp ρ = frobenius (TensorProduct A (FrobeniusTwist p A) B) p := by
    refine RingHom.ext fun z => ?_
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [RingHom.comp_apply, map_add] at hx hy ⊢; rw [hx, hy]
    | tmul x b =>
      let a : A := x
      simp only [RingHom.comp_apply, hρ, hσ, frobenius_def, Algebra.TensorProduct.tmul_pow]
      have e1 : algebraMap A B x * b ^ p = a • b ^ p := (Algebra.smul_def a (b ^ p)).symm
      have e2 : (x ^ p : FrobeniusTwist p A) = a • (1 : FrobeniusTwist p A) := by
        rw [Algebra.smul_def, mul_one]
        show (x ^ p : FrobeniusTwist p A) = (frobenius A p) (algebraMap A A a)
        rw [Algebra.algebraMap_self, RingHom.id_apply, frobenius_def]
        rfl
      rw [e1, e2, ← TensorProduct.smul_tmul]
  letI : Algebra (TensorProduct A (FrobeniusTwist p A) B) B := ρ.toAlgebra
  letI : Algebra (FrobeniusTwist p A) B := inferInstanceAs (Algebra A B)
  haveI : Algebra.FormallyEtale (FrobeniusTwist p A) B := inferInstanceAs (Algebra.FormallyEtale A B)
  haveI : IsScalarTower (FrobeniusTwist p A) (TensorProduct A (FrobeniusTwist p A) B) B :=
    IsScalarTower.of_algebraMap_eq fun x => by
      show algebraMap A B x = ρ (x ⊗ₜ[A] 1)
      rw [hρ, one_pow, mul_one]
  haveI hFE : Algebra.FormallyEtale (TensorProduct A (FrobeniusTwist p A) B) B :=
    Algebra.FormallyEtale.of_restrictScalars (R := FrobeniusTwist p A)
  have eA : (frobenius A p).comp (algebraMap A A) = frobenius A p := by
    rw [Algebra.algebraMap_self, RingHom.comp_id]
  haveI : Algebra.FiniteType A (FrobeniusTwist p A) := (eA ▸ hFA : ((frobenius A p).comp (algebraMap A A)).FiniteType)
  haveI : IsNoetherianRing (TensorProduct A B (FrobeniusTwist p A)) := Algebra.FiniteType.isNoetherianRing B _
  haveI : IsNoetherianRing (TensorProduct A (FrobeniusTwist p A) B) :=
    isNoetherianRing_of_ringEquiv _ (Algebra.TensorProduct.comm A B (FrobeniusTwist p A)).toRingEquiv
  have hρfin : ρ.Finite := RingHom.Finite.of_comp_finite (h1 ▸ hFB : (ρ.comp σ).Finite)
  haveI : Algebra.FiniteType (TensorProduct A (FrobeniusTwist p A) B) B := hρfin.finiteType
  haveI : Algebra.FinitePresentation (TensorProduct A (FrobeniusTwist p A) B) B :=
    Algebra.FinitePresentation.of_finiteType.mp inferInstance
  haveI : Algebra.Etale (TensorProduct A (FrobeniusTwist p A) B) B := ⟨inferInstance, inferInstance⟩
  have hbij : Function.Bijective ρ :=
    hER _ B (AssociatedGradedDimension.comap_bijective_of_comp_eq_frobenius σ ρ h1 h2) (fun b => ⟨σ b, by
      show ρ (σ b) = b ^ p
      rw [← RingHom.comp_apply, h1, frobenius_def]⟩)
  refine ⟨ρ.comp (Algebra.TensorProduct.comm A B (FrobeniusTwist p A)).toRingEquiv.toRingHom, fun b a => ?_, ?_⟩
  · simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
      AlgEquiv.coe_toRingEquiv, Algebra.TensorProduct.comm_tmul, hρ]
    exact mul_comm _ _
  · exact hbij.comp (Algebra.TensorProduct.comm A B (FrobeniusTwist p A)).bijective

variable {r : ℕ}

theorem charP_toricPolynomialRing (Q : AddSubmonoid (Fin r → ℤ)) (c : ℕ) : CharP (ToricPolynomialRing (ZMod p) Q c) p := by
  refine charP_of_injective_algebraMap (R := ZMod p) ?_ p
  intro a b h
  have h' : MvPolynomial.C (AddMonoidAlgebra.single 0 a) =
      (MvPolynomial.C (AddMonoidAlgebra.single 0 b) : ToricPolynomialRing (ZMod p) Q c) := by
    simpa [MvPolynomial.algebraMap_eq, AddMonoidAlgebra.coe_algebraMap] using h
  have h2 := MvPolynomial.C_injective (Fin c) (AddMonoidAlgebra (ZMod p) Q) h'
  exact AddMonoidAlgebra.single_right_inj.mp h2

theorem frobenius_toricPolynomialRing_finiteType (Q : AddSubmonoid (Fin r → ℤ)) (c : ℕ) (hQ : IsToric Q)
    [CharP (ToricPolynomialRing (ZMod p) Q c) p] : (frobenius (ToricPolynomialRing (ZMod p) Q c) p).FiniteType := by
  haveI : AddMonoid.FG Q := (AddMonoid.fg_iff_addSubmonoid_fg Q).mpr hQ.1
  haveI : Algebra.FiniteType (ZMod p) (ToricPolynomialRing (ZMod p) Q c) :=
    Algebra.FiniteType.trans (S := AddMonoidAlgebra (ZMod p) Q) inferInstance inferInstance
  have e : (frobenius (ToricPolynomialRing (ZMod p) Q c) p).comp (algebraMap (ZMod p) (ToricPolynomialRing (ZMod p) Q c)) =
      algebraMap (ZMod p) (ToricPolynomialRing (ZMod p) Q c) := Subsingleton.elim _ _
  refine RingHom.FiniteType.of_comp_finiteType (f := algebraMap (ZMod p) (ToricPolynomialRing (ZMod p) Q c)) ?_
  rw [e]
  exact RingHom.finiteType_algebraMap.mpr inferInstance

end ToricRelativeFrobenius
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts
