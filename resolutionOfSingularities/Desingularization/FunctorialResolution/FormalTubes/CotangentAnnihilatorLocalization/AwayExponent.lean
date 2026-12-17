import Desingularization.FunctorialResolution.FormalTubes.FittingConditions
open Polynomial

universe u

namespace Desingularization.FunctorialResolution.FormalTubes

namespace CotangentAnnihilatorLocalization

variable {k B : Type u} [Field k] [CommRing B] [Algebra k B]

theorem isScalarTower_polynomial {L : Type u} [CommRing L] [Algebra k L] [Algebra B L] [IsScalarTower k B L] (T : B) :
    @IsScalarTower k[X] B L (polynomialAlgebraOf (k := k) T).toSMul Algebra.toSMul (polynomialAlgebraOf (k := k) (algebraMap B L T)).toSMul := by
  refine @IsScalarTower.mk k[X] B L (polynomialAlgebraOf (k := k) T).toSMul Algebra.toSMul
    (polynomialAlgebraOf (k := k) (algebraMap B L T)).toSMul ?_
  intro p b l
  change (Polynomial.aeval T p * b) • l = Polynomial.aeval (algebraMap B L T) p * (b • l)
  rw [Algebra.smul_def, Algebra.smul_def, map_mul, Polynomial.aeval_algebraMap_apply, mul_assoc]

theorem annihilator_exponent_away {L : Type u} [CommRing L] [Algebra k L] [Algebra B L] [IsScalarTower k B L] (b : B)
    [IsLocalization.Away b L] (T : B) (T' : L) (hT : T' = algebraMap B L T) (h₃ : ℕ)
    (H : letI := polynomialAlgebraOf (k := k) T
      ∀ x : Algebra.H1Cotangent k[X] B, T ^ h₃ • x = 0) :
    letI := polynomialAlgebraOf (k := k) T'
    ∀ x : Algebra.H1Cotangent k[X] L, T' ^ h₃ • x = 0 := by
  subst hT
  letI iB : Algebra k[X] B := polynomialAlgebraOf (k := k) T
  letI iL : Algebra k[X] L := polynomialAlgebraOf (k := k) (algebraMap B L T)
  haveI : IsScalarTower k[X] B L := isScalarTower_polynomial (k := k) (L := L) T
  intro x
  obtain ⟨⟨y, s⟩, hs⟩ :=
    IsLocalizedModule.surj (Submonoid.powers b) (Algebra.H1Cotangent.map k[X] k[X] B L) x
  simp only at hs
  have hu : IsUnit (algebraMap B L (s : B)) := IsLocalization.map_units L s
  have hpow : (algebraMap B L T) ^ h₃ • x = T ^ h₃ • x := by
    rw [← map_pow, algebraMap_smul]
  rw [hpow]
  have key : (s : B) • (T ^ h₃ • x) = 0 := by
    rw [smul_smul, mul_comm, ← smul_smul, Submonoid.smul_def] at *
    rw [hs, ← LinearMap.map_smul, H y, map_zero]
  rw [← algebraMap_smul L (s : B) (T ^ h₃ • x)] at key
  exact (hu.smul_eq_zero).mp key

end CotangentAnnihilatorLocalization

end Desingularization.FunctorialResolution.FormalTubes
