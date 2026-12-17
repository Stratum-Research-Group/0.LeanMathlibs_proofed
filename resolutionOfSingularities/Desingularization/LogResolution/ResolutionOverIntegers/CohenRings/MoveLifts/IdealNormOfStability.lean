import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.SupremumAsIdealNorm
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
universe u
namespace SupremumIsIdealNormOfStability
variable {Λ : Type u} [CommRing Λ] {K : Type u} [Field K] [Algebra Λ K]
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {Vp : PerfectCompleteValuation p O} {m : ℕ} {t : Fin m → Λ}
theorem inBall_closed_of_open {π : IdealSheaf Λ K} {U : PointSpace Λ K} {P Q : UntiltPoint Vp Λ K t} {r : NNReal}
    (h : InBall (p := p) (π := π) (U := U) (AlgHom.id Λ K) P Q r true) :
    InBall (p := p) (π := π) (U := U) (AlgHom.id Λ K) P Q r false := by
  obtain ⟨c, j, j', τ, τ', h1, h2, h3, h4⟩ := h
  refine ⟨c, j, j', τ, τ', h1, h2, h3, ?_⟩
  simp only [if_true] at h4
  simp only [Bool.false_eq_true, if_false]
  exact le_of_lt h4
end SupremumIsIdealNormOfStability

theorem supremumIsIdealNormOfStability (Λ : Type u) [CommRing Λ] : SupremumIsIdealNormOfStability Λ := by
  intro K _ _ p _ O _ _ _ Vp m t j F om stab V T hpts hiso hq I hI
  obtain ⟨D, J, hD, hJ, hInv, hCo, hEq⟩ := hq I hI
  refine ⟨D, J, hD, ⟨hJ, hInv, hCo, ?_⟩, hEq⟩
  intro P hP Q hPQ
  rw [hEq Q (hpts P hP Q hPQ), hEq P hP]
  congr 1
  rcases hPQ.1 with h | h
  · exact (hiso I hI P hP).1 Q h
  · exact (hiso I hI P hP).2 Q (SupremumIsIdealNormOfStability.inBall_closed_of_open h)
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity
