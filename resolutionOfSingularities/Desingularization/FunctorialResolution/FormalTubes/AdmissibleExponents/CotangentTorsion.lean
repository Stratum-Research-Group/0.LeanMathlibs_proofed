import Desingularization.FunctorialResolution.FormalTubes.KaehlerLocalization.FittingIdeals
import Desingularization.FunctorialResolution.FormalTubes.CotangentAnnihilatorLocalization.AwayExponent
import Desingularization.FunctorialResolution.FormalTubes.ChartConditions
open Polynomial

universe u

namespace Desingularization.FunctorialResolution.FormalTubes

namespace AdmissibleExponents

variable {k B : Type u} [Field k] [CommRing B] [Algebra k B]

theorem cotangentTorsionBound_away {L : Type u} [CommRing L] [Algebra k L] [Algebra B L] [IsScalarTower k B L] (b : B)
    [IsLocalization.Away b L] (T : B) (T' : L) (hT : T' = algebraMap B L T) (h₃ : ℕ)
    (H : letI := polynomialAlgebraOf (k := k) T'
      ∀ x : Algebra.H1Cotangent k[X] L, T' ^ h₃ • x = 0) :
    letI := polynomialAlgebraOf (k := k) T
    ∀ y : Algebra.H1Cotangent k[X] B, ∃ n : ℕ, b ^ n • T ^ h₃ • y = 0 := by
  subst hT
  letI := polynomialAlgebraOf (k := k) T
  letI := polynomialAlgebraOf (k := k) (algebraMap B L T)
  haveI := CotangentAnnihilatorLocalization.isScalarTower_polynomial (k := k) (L := L) T
  intro y
  have h0 : Algebra.H1Cotangent.map k[X] k[X] B L (T ^ h₃ • y) = 0 := by
    rw [LinearMap.map_smul, ← algebraMap_smul L, map_pow]
    exact H _
  obtain ⟨⟨_, n, rfl⟩, hn⟩ := (IsLocalizedModule.eq_zero_iff (Submonoid.powers b)
    (Algebra.H1Cotangent.map k[X] k[X] B L)).1 h0
  exact ⟨n, hn⟩

end AdmissibleExponents

end Desingularization.FunctorialResolution.FormalTubes
