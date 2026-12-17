import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.HomogeneousComponentBounds.BallSupNormHypotheses
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.HomogeneousComponentBounds.BallSupNormFinsetSup
namespace Desingularization.LogResolution.ExistenceOfResolution.Denominators end Desingularization.LogResolution.ExistenceOfResolution.Denominators
namespace Desingularization.LogResolution.ExistenceOfResolution.Denominators.TwistedValuations end Desingularization.LogResolution.ExistenceOfResolution.Denominators.TwistedValuations

namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupNormOnBall end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupNormOnBall
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.UntiltSupNormOnBall end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.UntiltSupNormOnBall
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.ElementarySymmetricValuation end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.ElementarySymmetricValuation
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.SupNormOnBall end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.SupNormOnBall

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointSupport.SupNormOnBall.TeichmullerSupNorm end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointSupport.SupNormOnBall.TeichmullerSupNorm
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointSupport.SupNormOnBall
open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.UntiltSupNormOnBall Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.UntiltSupNormOnBall Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.ElementarySymmetricValuation Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.SupNormOnBall  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointSupport.SupNormOnBall.TeichmullerSupNorm NNReal
universe u

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointSupport.SupNormOnBall.monomialBallSupPowEqSup : MonomialBallSupPowEqSup.{u} := by
  intro p _ O _ _ _ V n S _ hAC C H γ m hγ1 hγ0 _
  classical
  have hN := ChartDistanceProperties.untiltNormIsValuation V
  choose d T hd0 hT using fun h : S => exists_supNormOnBall_pow_eq_finset_sup V hAC C h γ hγ1 hγ0 m
  set D : ℕ := ∏ h ∈ H, d h with hDdef
  have hD0 : 0 < D := Finset.prod_pos fun h _ => hd0 h
  have hdD : ∀ h ∈ H, d h ∣ D := fun h hh => Finset.dvd_prod_of_mem _ hh
  have hk0 : ∀ h ∈ H, D / d h ≠ 0 := fun h hh =>
    (Nat.div_pos (Nat.le_of_dvd hD0 (hdD h hh)) (hd0 h)).ne'
  set t0 : S := (∏ i, C.coord i ^ C.α i) ^ (m * D) with ht0def
  set Tall : Finset S :=
    H.biUnion (fun h => (T h).image fun t => t ^ (D / d h)) ∪ {t0} with hTall
  have ht0mem : t0 ∈ Tall := Finset.mem_union_right _ (Finset.mem_singleton_self _)
  refine ⟨D, Tall, hD0, ⟨m * D, ht0mem⟩, fun j τ₀ hl hd => ?_⟩
  set ξ := j (C.definingEquation p) with hξ
  set E := untiltNorm V ξ (j (∏ i, C.coord i ^ C.α i)) with hE
  set r := untiltNorm V ξ (j (∏ i, C.coord i ^ γ i)) with hr
  have hTh : ∀ h, (max (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.supNormOnBall V C j r h) (E ^ m)) ^ d h =
      (T h).sup fun t => untiltNorm V ξ (j t) :=
    fun h => hT h j τ₀ hl hd
  have hf_pow : ∀ (t : S) (k : ℕ), untiltNorm V ξ (j (t ^ k)) = untiltNorm V ξ (j t) ^ k :=
    fun t k => by rw [map_pow, untiltNorm_pow V hN hd]
  have hkey : ∀ h ∈ H, (max (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.supNormOnBall V C j r h) (E ^ m)) ^ D =
      ((T h).sup fun t => untiltNorm V ξ (j t)) ^ (D / d h) := by
    intro h hh
    rw [← hTh, ← pow_mul, Nat.mul_div_cancel' (hdD h hh)]
  have ht0 : untiltNorm V ξ (j t0) = (E ^ m) ^ D := by rw [ht0def, hf_pow, ← pow_mul]
  apply le_antisymm
  · rw [max_pow]
    refine max_le ?_ ?_
    · rw [sup_pow H _ hD0.ne']
      refine Finset.sup_le fun h hh => ?_
      calc Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.supNormOnBall V C j r h ^ D
            ≤ (max (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.supNormOnBall V C j r h) (E ^ m)) ^ D :=
            pow_le_pow_left₀ zero_le (le_max_left _ _) _
        _ = ((T h).sup fun t => untiltNorm V ξ (j t)) ^ (D / d h) := hkey h hh
        _ = (T h).sup (fun t => untiltNorm V ξ (j t) ^ (D / d h)) := sup_pow _ _ (hk0 h hh)
        _ ≤ Tall.sup fun t => untiltNorm V ξ (j t) := Finset.sup_le fun t ht => by
            rw [← hf_pow]
            exact Finset.le_sup (f := fun t => untiltNorm V ξ (j t)) (Finset.mem_union_left _
              (Finset.mem_biUnion.2 ⟨h, hh, Finset.mem_image.2 ⟨t, ht, rfl⟩⟩))
    · rw [← ht0]
      exact Finset.le_sup (f := fun t => untiltNorm V ξ (j t)) ht0mem
  · refine Finset.sup_le fun t ht => ?_
    rcases Finset.mem_union.1 ht with ht | ht
    · obtain ⟨h, hh, ht⟩ := Finset.mem_biUnion.1 ht
      obtain ⟨t', ht', rfl⟩ := Finset.mem_image.1 ht
      rw [hf_pow]
      calc untiltNorm V ξ (j t') ^ (D / d h)
            ≤ ((T h).sup fun t => untiltNorm V ξ (j t)) ^ (D / d h) :=
            pow_le_pow_left₀ zero_le (Finset.le_sup (f := fun t => untiltNorm V ξ (j t)) ht') _
        _ = (max (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.supNormOnBall V C j r h) (E ^ m)) ^ D := (hkey h hh).symm
        _ ≤ _ := pow_le_pow_left₀ zero_le
            (max_le_max (Finset.le_sup (f := fun h => Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.supNormOnBall V C j r h) hh)
              le_rfl) _
    · rw [Finset.mem_singleton.1 ht, ht0]
      exact pow_le_pow_left₀ zero_le (le_max_right _ _) _

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointSupport.SupNormOnBall
