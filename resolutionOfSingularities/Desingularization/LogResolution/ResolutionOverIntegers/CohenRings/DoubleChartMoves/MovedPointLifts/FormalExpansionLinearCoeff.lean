import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.MovedPointLifts.PartialDerivations
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.MovedPointLifts.PartialDerivationsExistence
import Mathlib.Algebra.TrivSqZeroExt.Ideal
import Mathlib.RingTheory.MvPowerSeries.Basic
import Mathlib.RingTheory.WittVector.Complete
import Desingularization.LogResolution.ResolutionOverIntegers.GradedChartConstruction.ChartGluing.FirstOrderTruncation
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BaseChartTransition

open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance MvPowerSeries

universe u w

namespace LinearTruncation

variable {n : ℕ}

lemma coeff_single_one_mul {R : Type*} [CommRing R] (f g : MvPowerSeries (Fin n) R) (l : Fin n) :
    coeff (Finsupp.single l 1) (f * g) =
      constantCoeff f * coeff (Finsupp.single l 1) g +
      coeff (Finsupp.single l 1) f * constantCoeff g := by
  classical
  rw [coeff_mul, Finsupp.antidiagonal_single]
  simp [Finset.Nat.antidiagonal_succ, coeff_zero_eq_constantCoeff_apply]

export Desingularization.LogResolution.ExistenceOfResolution.Denominators.ChartLiftEstimates.FirstOrderTruncation (linearTruncationHom firstOrderHomOfDerivations)

@[simp] lemma linearTruncationHom_fst {R : Type*} [CommRing R] (f : MvPowerSeries (Fin n) R) :
    (Desingularization.LogResolution.ExistenceOfResolution.Denominators.ChartLiftEstimates.FirstOrderTruncation.linearTruncationHom n R f).fst = constantCoeff f := by simp [Desingularization.LogResolution.ExistenceOfResolution.Denominators.ChartLiftEstimates.FirstOrderTruncation.linearTruncationHom]

@[simp] lemma linearTruncationHom_snd {R : Type*} [CommRing R] (f : MvPowerSeries (Fin n) R) (l : Fin n) :
    (Desingularization.LogResolution.ExistenceOfResolution.Denominators.ChartLiftEstimates.FirstOrderTruncation.linearTruncationHom n R f).snd l = coeff (Finsupp.single l 1) f := by simp [Desingularization.LogResolution.ExistenceOfResolution.Denominators.ChartLiftEstimates.FirstOrderTruncation.linearTruncationHom]

@[simp] lemma firstOrderHomOfDerivations_fst {S B : Type*} [CommRing S] [CommRing B] (ν : Fin n → S)
    (D : Fin n → Derivation ℤ S S) (j : S →+* B) (s : S) : (Desingularization.LogResolution.ExistenceOfResolution.Denominators.ChartLiftEstimates.FirstOrderTruncation.firstOrderHomOfDerivations ν D j s).fst = j s := by
  simp [Desingularization.LogResolution.ExistenceOfResolution.Denominators.ChartLiftEstimates.FirstOrderTruncation.firstOrderHomOfDerivations]

@[simp] lemma firstOrderHomOfDerivations_snd {S B : Type*} [CommRing S] [CommRing B] (ν : Fin n → S)
    (D : Fin n → Derivation ℤ S S) (j : S →+* B) (s : S) (l : Fin n) :
    (Desingularization.LogResolution.ExistenceOfResolution.Denominators.ChartLiftEstimates.FirstOrderTruncation.firstOrderHomOfDerivations ν D j s).snd l = j (D l s) * j (ν l) := by
  simp [Desingularization.LogResolution.ExistenceOfResolution.Denominators.ChartLiftEstimates.FirstOrderTruncation.firstOrderHomOfDerivations]

end LinearTruncation

open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BaseChartTransition.LinearTruncation

theorem formalExpansionLinearCoeffEq (p : ℕ) [Fact p.Prime] (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p]
    (n : ℕ) (S : Type w) [CommRing S] : FormalExpansionLinearCoeffEq p O n S := by
  intro C D hD j J hJ s l
  let δ : S → WittVector p O := fun s => coeff (Finsupp.single l 1) (J s) - j (D l s) * j (C.logFactor l)
  have hadd : ∀ a b, δ (a + b) = δ a + δ b := fun a b => by simp only [δ, map_add]; ring
  have hmul : ∀ a b, δ (a * b) = j a * δ b + j b * δ a := fun a b => by
    simp only [δ, map_mul, coeff_single_one_mul, hJ.1, Derivation.leibniz, smul_eq_mul, map_add]; ring
  have ht : ∀ m, δ (C.coord m) = 0 := fun m => by
    simp only [δ]
    rw [hJ.2 m, hD l m]
    by_cases hlm : l = m
    · subst hlm; simp [← c_eq_algebraMap, coeff_C, coeff_C_mul, coeff_X]
    · simp [← c_eq_algebraMap, coeff_C, coeff_C_mul, coeff_X, hlm,
        Finsupp.single_left_inj one_ne_zero]
  have hs := NilpotentLifting.isPBasisSpanningModPrime_of_isPBasis C.fpair.2.2
  have hz := DerivationOfLift.eq_zero_of_forall_mem_pow
    (WittVector.isAdicCompleteIdealSpanP (p := p) (k := O)).toIsHausdorff (δ s)
    (fun k => DerivationSections.apply_mem_span_pow_of_isPBasisSpanningModPrime hs j δ hadd hmul ht k s)
  exact sub_eq_zero.mp hz

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BaseChartTransition
