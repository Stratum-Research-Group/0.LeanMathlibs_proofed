import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.TeichmullerCorrespondence
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.DoubleChartCorrespondence
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.UniformizerFactorization
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltNormTheorems
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.BallPointTheorems
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FractionFieldNormTransfer end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FractionFieldNormTransfer
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.NormFunctionTransfer
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart  Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence NNReal
universe u
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

section
variable {Λ K kb Kb : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [CommRing kb] [Field Kb] [Algebra kb Kb]
variable {m : ℕ} {t : Fin m → Λ}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.NormFunctionTransfer.exists_isChartForm_corresponds_of_isChartLift (V : PerfectCompleteValuation p O) (hAC : MonicPolynomialsHaveRoots V)
    (hEveryPointCorrespondsToTilt : ∀ (n : ℕ) (S : Type u) [CommRing S], EveryPointCorrespondsToTilt V n S) (hTP : ExistsTiltPointOfChartPoint V Λ K kb Kb)
    (D : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.DoubleChart p Λ K kb Kb) (P : UntiltPoint V Λ K t) (j : D.S →+* WittVector p O)
    (h : D.IsChartLift V P j) :
    ∃ (τP : TiltPoint V kb Kb) (τ : D.S →+* O), D.IsChartForm V τP τ ∧ Corresponds V D.C j τ := by
  obtain ⟨_hR, ⟨τ₀, hL⟩, hD, _hspan, _hη⟩ := h
  have hsh := Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.sharpSurjectiveOfAlgClosed V hAC (j (D.C.definingEquation p)) hD
  choose σ hσ using fun i => hsh (j (D.C.coord i))
  obtain ⟨τ, -, hcorr, -⟩ := hEveryPointCorrespondsToTilt D.n D.S hAC D.C j τ₀ σ hL hD hσ
  obtain ⟨τP, hτP⟩ := hTP D τ hcorr.1
  exact ⟨τP, τ, hτP, hcorr⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.NormFunctionTransfer.corresponds_and_untiltNorm_of_isTeichmullerLift (V : PerfectCompleteValuation p O) (hAC : MonicPolynomialsHaveRoots V)
    (hTeichmullerLiftIsChartLift : ∀ (n : ℕ) (S : Type u) [CommRing S], TeichmullerLiftIsChartLift V n S)
    (hCB : ∀ (n : ℕ) (S : Type u) [CommRing S], CorrespondenceIffNearTeichmullerLift V n S)
    {n : ℕ} {S : Type u} [CommRing S] (C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S) (τ : S →+* O)
    (j : S →+* WittVector p O)
    (ht : IsTiltPoint V C τ) (hj : IsTeichmullerLift C τ j) :
    Corresponds V C j τ ∧ untiltNorm V (j (C.definingEquation p)) (j (∏ i, C.coord i ^ C.α i)) = V.v (boundaryMonomialAt C τ) := by
  obtain ⟨hL, hD⟩ := hTeichmullerLiftIsChartLift n S C τ j ht hj
  have hN := Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V (j (C.definingEquation p)) hD
  have hx : j (∏ i, C.coord i ^ C.α i) = WittVector.teichmuller p (boundaryMonomialAt C τ) := by
    simp only [boundaryMonomialAt, map_prod, map_pow, hj.2]
  refine ⟨(hCB n S hAC C j j _ τ hL hD ht hj).2 ⟨isNear_self V C j, ?_⟩, ?_⟩
  · rw [chartDistance_self]; exact zero_le
  · rw [hx, hN.1]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.NormFunctionTransfer.exists_isChartLift_corresponds_of_isChartForm (V : PerfectCompleteValuation p O) (hAC : MonicPolynomialsHaveRoots V) [IsLocalRing Λ] {κ : Type u} [Field κ] [CharP κ p]
    {red₀ : Λ →+* κ} {e : ℕ} {s : Fin e → Λ} {φ : Λ →+* Λ} {Kκ : Type u} [Field Kκ] [Algebra κ Kκ]
    (hB : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Λ p κ red₀ s t φ)
    (hTL : ∀ (n : ℕ) (S : Type u) [CommRing S], ExistsUniqueTeichmullerLift (p := p) (O := O) n S)
    (hTeichmullerLiftIsChartLift : ∀ (n : ℕ) (S : Type u) [CommRing S], TeichmullerLiftIsChartLift V n S)
    (hCB : ∀ (n : ℕ) (S : Type u) [CommRing S], CorrespondenceIffNearTeichmullerLift V n S)
    (hUL : ExistsUntiltPointOfLiftOfBoundaryParameters V Λ K κ Kκ hB)
    (D : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.DoubleChart p Λ K κ Kκ) (τP : TiltPoint V κ Kκ) (τ : D.S →+* O) (h : D.IsChartForm V τP τ) :
    ∃ (P : UntiltPoint V Λ K t) (j : D.S →+* WittVector p O), D.IsChartLift V P j ∧ Corresponds V D.C j τ ∧
      untiltNorm V (j (D.C.definingEquation p)) (j (∏ i, D.C.coord i ^ D.C.α i)) = V.v (boundaryMonomialAt D.C τ) := by
  obtain ⟨_hR, htilt, _hη⟩ := h
  obtain ⟨j, hj, -⟩ := hTL D.n D.S D.C τ
  obtain ⟨hL, hD⟩ := hTeichmullerLiftIsChartLift D.n D.S D.C τ j htilt hj
  obtain ⟨P, hP⟩ := hUL hAC D j _ hL hD
  obtain ⟨hc, hu⟩ := corresponds_and_untiltNorm_of_isTeichmullerLift V hAC hTeichmullerLiftIsChartLift hCB D.C τ j htilt hj
  exact ⟨P, j, hP, hc, hu⟩
end
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.NormFunctionTransfer
