import Desingularization.FunctorialResolution.Ingredients.FlatBaseChangeProperties
import Desingularization.FunctorialResolution.Ingredients.NormalizedBlowupProperties
import Desingularization.FunctorialResolution.NormalizedBlowupOfIntegralClosurePowers
import Desingularization.HironakaResolution.Schemes.IdealSheafDataSupplement
import Desingularization.StatementDefinitionsSupplement
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Polynomial

universe u

namespace Desingularization.FunctorialResolution.Ingredients

def powMulIntegralClosurePowPreimage {A : Type u} [CommRing A] (I₀ K : Ideal A) (s d : ℕ) : Set A :=
  {x | algebraMap A (integralClosure A (FractionRing A)) x ∈
    (I₀.map (algebraMap A (integralClosure A (FractionRing A)))) ^ s *
      Ideal.span (integralClosureSet ((K.map (algebraMap A (integralClosure A (FractionRing A)))) ^ d))}

def NormalizationSectionsEqIntegralClosure : Prop :=
  ∀ (S X : Scheme.{u}) [IsNoetherian S] [IsReduced S] (π : X ⟶ S) [QuasiCompact π] [QuasiSeparated π]
    (K : S.IdealSheafData), IsNowhereDense (K.support : Set S) → IsNormalizedBlowup π K → ∀ U : S.affineOpens,
    ∃ φ : Γ(π.normalization, π.fromNormalization ⁻¹ᵁ U.1) ≃+*
        integralClosure Γ(S, U.1) (FractionRing Γ(S, U.1)),
      ∀ x, φ ((π.fromNormalization.app U.1).hom x) = algebraMap _ _ x

def TowerLocalizationNoetherianReduced : Prop :=
  ∀ (k : Type u) [Field k] (j : ℕ) (R : Desingularization.FunctorialResolution.FunctorialBlowupTower k j) (W : Desingularization.Functorial.Variety k) (w : W.scheme),
    IsNoetherian (R.localScheme W w) ∧ IsReduced (R.localScheme W w)

end Desingularization.FunctorialResolution.Ingredients

namespace Desingularization.FunctorialResolution.IdealIntegralClosure

open Desingularization.FunctorialResolution.Ingredients

theorem map_mem_integralClosure_map {A B : Type u} [CommRing A] [CommRing B] (f : A →+* B) (I : Ideal A) {x : A}
    (hx : x ∈ integralClosureSet I) : f x ∈ integralClosureSet (I.map f) := by
  have hφ : ∀ p : reesAlgebra I,
      ((Polynomial.mapRingHom f).comp (algebraMap (reesAlgebra I) A[X])) p ∈ reesAlgebra (I.map f) := by
    intro p
    rw [mem_reesAlgebra_iff]
    intro i
    have hp := (mem_reesAlgebra_iff I (p : A[X])).mp p.2 i
    rw [RingHom.comp_apply, Polynomial.coe_mapRingHom, Polynomial.coeff_map, ← Ideal.map_pow]
    exact Ideal.mem_map_of_mem f hp
  have h := IsIntegral.map_of_comp_eq
    (((Polynomial.mapRingHom f).comp (algebraMap (reesAlgebra I) A[X])).codRestrict
      (reesAlgebra (I.map f)) hφ)
    (Polynomial.mapRingHom f) (RingHom.ext fun _ => rfl) hx
  show IsIntegral (reesAlgebra (I.map f)) (Polynomial.monomial 1 (f x) : B[X])
  simpa [Polynomial.map_monomial] using h

theorem mem_integralClosure_of_mem {A : Type u} [CommRing A] (I : Ideal A) {x : A} (hx : x ∈ I) : x ∈ integralClosureSet I := by
  have hm : (Polynomial.monomial 1 x : A[X]) ∈ reesAlgebra I :=
    reesAlgebra.monomial_mem.mpr (by rwa [pow_one])
  show IsIntegral (reesAlgebra I) (Polynomial.monomial 1 x : A[X])
  exact isIntegral_algebraMap (x := (⟨_, hm⟩ : reesAlgebra I))

end Desingularization.FunctorialResolution.IdealIntegralClosure
