import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.MonomialValuationBound
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.ChartLiftBalls
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.UnitBallSubalgebra
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltLocalRing
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls
namespace VanishingLogCoordinates
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart NNReal

universe u
section
variable {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K]
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] {Vp : PerfectCompleteValuation p O}
variable {m : ℕ} {t : Fin m → Λ} {π : IdealSheaf Λ K} {U : PointSpace Λ K}

theorem untiltNorm_congr_of_span_eq {ξ ξ' : WittVector p O} (h : Ideal.span {ξ} = Ideal.span {ξ'})
    (x : WittVector p O) :
    untiltNorm Vp ξ x = untiltNorm Vp ξ' x := by
  unfold untiltNorm
  have key : ∀ c : O, Ideal.span ({WittVector.teichmuller p c, ξ} : Set (WittVector p O)) =
      Ideal.span ({WittVector.teichmuller p c, ξ'} : Set (WittVector p O)) := by
    intro c
    rw [Set.insert_eq, Set.insert_eq, Ideal.span_union, Ideal.span_union, h]
  simp_rw [key]

theorem span_untiltGenerator_eq_span_definingEquation {c : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ZariskiChart p π U} {P : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltPoint Vp Λ K t}
    {j : c.S →+* WittVector p O} {τ : Fin c.n → O}
    (hL : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsChartLift c (AlgHom.id Λ K) P j τ) :
    Ideal.span {P.ξ} = Ideal.span {j (c.C.definingEquation p)} := by
  have hCy := ChartDistanceProperties.untiltFieldIsValued Vp
  obtain ⟨h, he⟩ := hL.2.2 0 (c.C.definingEquation p) (by
    rw [map_zero]; exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _))
  have hz : P.η ⟨(AlgHom.id Λ K) ((0 : c.A) : K), h⟩ = 0 := by
    have h0 : (⟨(AlgHom.id Λ K) ((0 : c.A) : K), h⟩ : P.R) = 0 := by ext; simp
    rw [h0, map_zero]
  rw [hz] at he
  have _h1 := (hCy P.ξ P.dist).2.1
  have hm : Ideal.Quotient.mk (Ideal.span {P.ξ}) (j (c.C.definingEquation p)) = 0 :=
    (IsFractionRing.injective (UntiltRing Vp P.ξ) (UntiltField Vp P.ξ)) (by rw [he, map_zero])
  rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton'] at hm
  obtain ⟨a, ha⟩ := hm
  have hu := isUnitOfDistinguishedDvd Vp P.ξ (j (c.C.definingEquation p)) a P.dist
    (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GaussNormBallPoints.liftEquationIsDistinguished Vp c.n c.S c.C j τ hL.2.1) (by rw [← ha, mul_comm])
  rw [← ha, mul_comm]
  exact (Ideal.span_singleton_mul_right_unit hu _).symm

theorem seminorm_eq_untiltNorm_of_isChartLift {c : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ZariskiChart p π U} {P : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltPoint Vp Λ K t}
    {j : c.S →+* WittVector p O} {τ : Fin c.n → O}
    (hL : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsChartLift c (AlgHom.id Λ K) P j τ) (a : c.A) (s : c.S)
    (hs : Ideal.Quotient.mk _ s = c.fch.ι a) :
    P.seminorm (a : K) = untiltNorm Vp (j (c.C.definingEquation p)) (j s) := by
  have hCy := ChartDistanceProperties.untiltFieldIsValued Vp
  obtain ⟨h, he⟩ := hL.2.2 a s hs
  have h' : (a : K) ∈ P.R := by simpa using h
  unfold Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltPoint.seminorm
  rw [dif_pos h']
  have e1 : P.η ⟨(a : K), h'⟩ = P.η ⟨_, h⟩ := by congr 1
  rw [e1, ← he, (hCy P.ξ P.dist).2.2.2.2.2.1, (hCy P.ξ P.dist).1, untiltNorm_congr_of_span_eq (span_untiltGenerator_eq_span_definingEquation hL)]

end
end VanishingLogCoordinates
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls
