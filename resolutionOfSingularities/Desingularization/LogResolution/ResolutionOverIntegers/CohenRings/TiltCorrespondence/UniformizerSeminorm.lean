import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.TiltAffineSupremum
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.UntiltNormTeichmullerDifference
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.StrictLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.UntiltPoint
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.DoubleChartCorrespondence
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TubesInCharts end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TubesInCharts
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.CenterLeIffTiltCenterLeOnChart
open Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart  NNReal Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.RationalIdealNormTransferInChart
universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

section
variable (V : PerfectCompleteValuation p O)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.CenterLeIffTiltCenterLeOnChart.untiltNorm_prod (hN : UntiltNormIsValuation V) {ξ : WittVector p O} (hξ : IsDistinguished V ξ) {ι : Type*}
    (s : Finset ι) (f : ι → WittVector p O) :
    untiltNorm V ξ (∏ i ∈ s, f i) = ∏ i ∈ s, untiltNorm V ξ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (hN ξ hξ).2.2.2.2.2.2.2.2.2.1 1 isUnit_one
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.prod_insert ha, (hN ξ hξ).2.1, ih]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.CenterLeIffTiltCenterLeOnChart.untiltNorm_pow (hN : UntiltNormIsValuation V) {ξ : WittVector p O} (hξ : IsDistinguished V ξ) (x : WittVector p O)
    (k : ℕ) : untiltNorm V ξ (x ^ k) = untiltNorm V ξ x ^ k := by
  induction k with
  | zero => simpa using (hN ξ hξ).2.2.2.2.2.2.2.2.2.1 1 isUnit_one
  | succ k ih => rw [pow_succ, (hN ξ hξ).2.1, ih, pow_succ]

variable {Λ K kb Kb : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [CommRing kb] [Field Kb] [Algebra kb Kb]
variable {m : ℕ} {t : Fin m → Λ}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.CenterLeIffTiltCenterLeOnChart.seminorm_uniformizer_ne_zero (hN : UntiltNormIsValuation V) (D : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.DoubleChart p Λ K kb Kb) (P : UntiltPoint V Λ K t) (τP : TiltPoint V kb Kb)
    (hC : D.Corresponds V P τP) : P.seminorm ((D.πR : D.R) : K) ≠ 0 := by
  obtain ⟨j, τ, hj, -, hc⟩ := hC
  have hd : IsDistinguished V (j (D.C.definingEquation p)) := by obtain ⟨_, _, hd, _, _⟩ := hj; exact hd
  rw [seminorm_eq_untiltNorm_of_isChartLift V hN D P j hj D.πR (∏ i, D.C.coord i ^ D.C.α i) D.hπ.symm]
  have hx : boundaryMonomialAt D.C τ ≠ 0 := hc.1.1
  have hxl : V.v (boundaryMonomialAt D.C τ) < 1 := hc.1.2
  have key : untiltNorm V (j (D.C.definingEquation p)) (j (∏ i, D.C.coord i ^ D.C.α i)) = V.v (boundaryMonomialAt D.C τ) := by
    rw [map_prod, untiltNorm_prod V hN hd, boundaryMonomialAt, map_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [map_pow, untiltNorm_pow V hN hd, map_pow]
    by_cases hi : i ∈ D.C.xs
    · congr 1
      have hti : τ (D.C.coord i) ≠ 0 := by
        intro h0
        apply hx
        rw [boundaryMonomialAt]
        exact Finset.prod_eq_zero (Finset.mem_univ i)
          (by rw [h0]; exact zero_pow (by have := D.C.α_pos i hi; omega))
      have hvt : 0 < V.v (τ (D.C.coord i)) := pos_iff_ne_zero.2 fun h => hti (V.eq_zero _ h)
      have hE : V.v (boundaryMonomialAt D.C τ) * V.v (τ (D.C.coord i)) < V.v (τ (D.C.coord i)) :=
        mul_lt_of_lt_one_left hvt hxl
      have hm := Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CorrespondencePreservesDist.max_untiltNorm_eq_of_untiltNorm_sub_le V hN hd (j (D.C.coord i))
        (WittVector.teichmuller p (τ (D.C.coord i))) _ (hc.2.1 i hi)
      rw [(hN _ hd).1, max_eq_left hE.le] at hm
      rcases le_total (untiltNorm V (j (D.C.definingEquation p)) (j (D.C.coord i)))
          (V.v (boundaryMonomialAt D.C τ) * V.v (τ (D.C.coord i))) with h | h
      · rw [max_eq_right h] at hm; exact absurd hm hE.ne
      · rw [max_eq_left h] at hm; exact hm
    · rw [D.C.α_zero i hi, pow_zero, pow_zero]
  rw [key]
  exact_mod_cast fun h => hx (V.eq_zero _ h)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.CenterLeIffTiltCenterLeOnChart.seminorm_tiltUniformizer_ne_zero (D : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.DoubleChart p Λ K kb Kb) (P : UntiltPoint V Λ K t) (τP : TiltPoint V kb Kb)
    (hC : D.Corresponds V P τP) : τP.seminorm ((D.πRb : D.Rb) : Kb) ≠ 0 := by
  obtain ⟨j, τ, -, hτ, hc⟩ := hC
  rw [seminorm_eq_v_of_isChartForm V D τP τ hτ D.πRb (∏ i, D.C.coord i ^ D.C.α i) D.hπb.symm, apply_prod_pow_exponent_eq_boundaryMonomialAt D τ]
  exact_mod_cast fun h => hc.1.1 (V.eq_zero _ h)
end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.CenterLeIffTiltCenterLeOnChart
