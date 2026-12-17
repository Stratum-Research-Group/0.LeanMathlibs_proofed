import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.ReesConditionOnPolydisc
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.UntiltSeminorms.UntiltPointSeminorm
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.TiltAffineSupremum
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.UniformizerFactorization
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.FractionNormOnTilt
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.ChartLiftSeminorm
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.ChartLiftFormCorrespondence
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.UntiltPointOfLift
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.CorrespondenceNearTeichmuller
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.TeichmullerLift
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltChartTheorems
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.CentredSeminorms.MaxSeminormUntiltBound
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltPairOfTiltPair end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltPairOfTiltPair
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.UntiltReesConditionOfTilt
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart  Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence NNReal
universe u

section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {Λ K kb Kb : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [CommRing kb] [Field Kb] [Algebra kb Kb]
  {m : ℕ} {t : Fin m → Λ}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.UntiltReesConditionOfTilt.seminorm_nonneg {V : PerfectCompleteValuation p O} (P : UntiltPoint V Λ K t) (f : K) : 0 ≤ P.seminorm f := by
  unfold UntiltPoint.seminorm; split_ifs <;> simp

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.UntiltReesConditionOfTilt.seminorm_le_untiltMaxNorm {V : PerfectCompleteValuation p O} (P : UntiltPoint V Λ K t) (T : Finset K) {f : K} (hf : f ∈ T) : P.seminorm f ≤ untiltMaxNorm P T :=
  Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FractionFieldNormTransfer.le_biSup_of_mem T _ hf

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.UntiltReesConditionOfTilt.untiltMaxNorm_nonneg {V : PerfectCompleteValuation p O} (P : UntiltPoint V Λ K t) (T : Finset K) : 0 ≤ untiltMaxNorm P T :=
  Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FractionFieldNormTransfer.biSup_nonneg T _ (seminorm_nonneg P)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.UntiltReesConditionOfTilt.mem_support_and_seminorm_le_one_of_isChartLift {V : PerfectCompleteValuation p O} (D : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.DoubleChart p Λ K kb Kb) (P : UntiltPoint V Λ K t)
    (j : D.S →+* WittVector p O)
    (hP : D.IsChartLift V P j) : ∀ x ∈ D.R, x ∈ P.R ∧ P.seminorm x ≤ 1 := by
  intro x hx
  obtain ⟨hR, -⟩ := id hP
  exact ⟨hR ⟨x, hx⟩, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.NormFunctionTransfer.seminorm_affineRing_le_one_of_isChartLift V D P j hP ⟨x, hx⟩⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.UntiltReesConditionOfTilt.seminorm_le_untiltMaxNorm_pow_of_mem_idealIntegralClosure {V : PerfectCompleteValuation p O} (D : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.DoubleChart p Λ K kb Kb) (P : UntiltPoint V Λ K t)
    (j : D.S →+* WittVector p O)
    (hP : D.IsChartLift V P j) (T : Finset K) (hT : ∀ f ∈ T, f ∈ D.R) (d : ℕ) (h : K) (hh : h ∈ D.R)
    (hi : h ∈ idealIntegralClosure D.R ((Submodule.span D.R (T : Set K) ^ d : Submodule D.R K) : Set K)) :
    P.seminorm h ≤ untiltMaxNorm P T ^ d := by
  let w := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.UntiltPointLocalSeminorm.toLocalSeminorm (Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltFieldIsValued V) P
  have hR : ∀ x ∈ D.R, x ∈ w.R ∧ w.v x ≤ 1 := mem_support_and_seminorm_le_one_of_isChartLift D P j hP
  have ht := untiltMaxNorm_nonneg P T
  have hTw : (T : Set K) ⊆ w.R := fun f hf => (hR f (hT f hf)).1
  have hb := Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltPairOfTiltPair.mem_point_and_toFun_le_pow_of_mem_span_pow w D.R hR hTw ht (fun g hg => seminorm_le_untiltMaxNorm P T hg) d
  exact Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltPairOfTiltPair.toFun_le_of_mem_idealIntegralClosure w D.R hR (I := ((Submodule.span D.R (T : Set K) ^ d : Submodule D.R K) : Set K))
    (fun x hx => (hb x hx).1) (hR h hh).1 hi (pow_nonneg ht d) (fun g hg => (hb g hg).2)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.UntiltReesConditionOfTilt.seminorm_uniformizer_pow_le_untiltMaxNorm {V : PerfectCompleteValuation p O} (D : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.DoubleChart p Λ K kb Kb) (P : UntiltPoint V Λ K t)
    (j : D.S →+* WittVector p O)
    (hP : D.IsChartLift V P j) (T : Finset K) (hT : ∀ f ∈ T, f ∈ D.R) (M : ℕ) (c : T → K)
    (hc : ((D.πR : K)) ^ M = ∑ f : T, c f * f) (hcR : ∀ f, c f ∈ D.R) :
    P.seminorm ((D.πR : D.R) : K) ^ M ≤ untiltMaxNorm P T := by
  let w := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.UntiltPointLocalSeminorm.toLocalSeminorm (Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltFieldIsValued V) P
  have hR : ∀ x ∈ D.R, x ∈ w.R ∧ w.v x ≤ 1 := mem_support_and_seminorm_le_one_of_isChartLift D P j hP
  have h1 : w.v (((D.πR : D.R) : K) ^ M) = w.v ((D.πR : D.R) : K) ^ M :=
    Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltPairOfTiltPair.toFun_pow (hR _ D.πR.2).1 M
  have h2 := Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltPairOfTiltPair.sum_mem_and_toFun_sum_le (w := w) (untiltMaxNorm_nonneg P T) Finset.univ (fun f : T => c f * f) (fun f _ => by
    have hf := hT f f.2
    refine ⟨mul_mem (hR _ (hcR f)).1 (hR _ hf).1, ?_⟩
    show w.v (c f * f) ≤ untiltMaxNorm P T
    rw [w.mul _ (hR _ (hcR f)).1 _ (hR _ hf).1]
    calc w.v (c f) * w.v f ≤ 1 * w.v f := mul_le_mul_of_nonneg_right (hR _ (hcR f)).2 (w.nonneg _)
      _ = P.seminorm f := one_mul _
      _ ≤ untiltMaxNorm P T := seminorm_le_untiltMaxNorm P T f.2)
  rw [← hc, h1] at h2
  exact h2.2

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.UntiltReesConditionOfTilt.exists_isChartLift_isTeichmullerLift (V : PerfectCompleteValuation p O) [IsLocalRing Λ] {κ : Type u} [Field κ] [CharP κ p] [Algebra κ Kb]
    {red₀ : Λ →+* κ} {e : ℕ} {s : Fin e → Λ} {φ : Λ →+* Λ} (hB : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Λ p κ red₀ s t φ)
    (hAC : MonicPolynomialsHaveRoots V) (D : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.DoubleChart p Λ K κ Kb) (τP : TiltPoint V κ Kb) (τ : D.S →+* O)
    (h : D.IsChartForm V τP τ) :
    ∃ (P : UntiltPoint V Λ K t) (j : D.S →+* WittVector p O), D.IsChartLift V P j ∧ IsTeichmullerLift D.C τ j ∧ D.Corresponds V P τP ∧
      Corresponds V D.C j τ ∧ untiltNorm V (j (D.C.definingEquation p)) (j (∏ i, D.C.coord i ^ D.C.α i)) = V.v (boundaryMonomialAt D.C τ) := by
  obtain ⟨j, hj, -⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.existsUniqueTeichmullerLift (p := p) (O := O) D.n D.S D.C τ
  have htp : IsTiltPoint V D.C τ := h.2.1
  obtain ⟨hL, hD⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.teichmullerLiftIsChartLift V D.n D.S D.C τ j htp hj
  obtain ⟨P, hP⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.existsUntiltPointOfLift_of_untiltNormIsValuation V Λ K κ Kb hB (Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V) hAC D j _ hL hD
  obtain ⟨hc, hu⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.NormFunctionTransfer.corresponds_and_untiltNorm_of_isTeichmullerLift V hAC (fun n S _ => Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.teichmullerLiftIsChartLift V n S)
    (fun n S _ => Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.correspondenceIffNearTeichmullerLift_of_untiltNormIsValuation V n S (Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V)) D.C τ j htp hj
  exact ⟨P, j, hP, hj, ⟨j, τ, hP, h, hc⟩, hc, hu⟩

end
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.UntiltReesConditionOfTilt
