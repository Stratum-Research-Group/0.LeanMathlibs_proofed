import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.CotangentCokernelBound
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.CenteredChartLifts
import Desingularization.LogResolution.ResolutionOverIntegers.Complements.LogCoordinateCharts.GenericLocalRingEvaluation
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.AffineChartEvaluation
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction MvPolynomial
open Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction (evalAffineChart)
open Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.IdealNormLowerBound (aeval_mem_subalgebra exists_exp_neg_nat_lt isOpen_setOf_lt_idealNorm isOpen_setOf_idealNorm_lt homogenize isHomogeneous_homogenize_totalDegree aeval_div_homogenize)

universe u

section
variable {Λ : Type u} [CommRing Λ] {p e m : ℕ} {t : Fin m → Λ}

theorem idealNorm_pow_of_mem_normSphere (S : EmbeddedPointData Λ p e t) {w₀ : LocalSeminorm Λ S.K} (h : w₀ ∈ S.F.normSphere) (n : ℕ) :
    idealNorm S.F.X S.F.π w₀ ^ n = Real.exp (-(n : ℝ)) := by
  rw [h.2, ← Real.exp_nat_mul]
  ring_nf

theorem coordinates_ne_zero (S : EmbeddedPointData Λ p e t) (a : Fin (S.N + 1)) : S.s a ≠ 0 := S.isOpenInProjectiveSpace.1 a

theorem evalAffineChart_mem_chart (S : EmbeddedPointData Λ p e t) {w₀ : LocalSeminorm Λ S.K} {a : Fin (S.N + 1)} (ha : IsCentredInChart S w₀ a)
    (G : MvPolynomial (Fin S.N) Λ) : Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.evalAffineChart S.s a G ∈ S.e.η := by
  obtain ⟨R, -, -, hR⟩ := ha
  refine aeval_mem_subalgebra S.e.η _ (fun i => ?_) G
  obtain ⟨y, hy, -⟩ := hR (a.succAbove i)
  rw [← hy]
  exact y.2

end

section
variable {Λ : Type u} [CommRing Λ] [IsLocalRing Λ] {p : ℕ} [Fact p.Prime] {κ : Type u} [Field κ] [CharP κ p]
  {red : Λ →+* κ} {e m : ℕ} {s : Fin e → Λ} {t : Fin m → Λ} {φ : Λ →+* Λ}

theorem exists_isOpen_lt_seminorm_evalAffineChart (hCF : FormIdealNormContinuous Λ p κ red s t φ) (hB : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Λ p κ red s t φ) (S : EmbeddedPointData.{u} Λ p e t)
    (a : Fin (S.N + 1)) (ha : IsCentredInChart S S.w a) (Gm : MvPolynomial (Fin S.N) Λ) (hu : IsUnitIn S.wY.R (Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.evalAffineChart S.s a Gm)) :
    ∃ r : ℝ, 0 < r ∧ ∃ O : Set (LocalSeminorm Λ S.K), @IsOpen _ S.F.topology O ∧ S.w ∈ O ∧ ∀ w₀ ∈ O, w₀ ∈ S.F.normSphere →
      IsCentredInChart S w₀ a → ∃ y : S.e.η, (y : S.KY) = Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.evalAffineChart S.s a Gm ∧ r < w₀.v (S.e.ρ y) := by
  let y : S.e.η := ⟨_, evalAffineChart_mem_chart S ha Gm⟩
  obtain ⟨hle, -, hv⟩ := S.hover
  have ht0 : 0 < S.w.v (S.e.ρ y) := by
    rw [← hv y hu.1]
    refine lt_of_le_of_ne (S.wY.nonneg _) (fun h => ?_)
    exact ((S.wY.supp _ hu.1).1 h.symm) hu
  set r := S.w.v (S.e.ρ y) / 2
  obtain ⟨n, hn⟩ := exists_exp_neg_nat_lt (half_pos ht0)
  obtain ⟨J, hJ1, hJ2, hval⟩ := hCF hB S Gm.totalDegree n (homogenize a Gm.totalDegree Gm) (isHomogeneous_homogenize_totalDegree a Gm)
  have hyD : (y : S.KY) = aeval (fun i => S.s i / S.s a) (homogenize a Gm.totalDegree Gm) := by
    rw [aeval_div_homogenize S.s a (coordinates_ne_zero S a)]
  refine ⟨r, half_pos ht0, {w' | r < idealNorm S.F.X J w'}, isOpen_setOf_lt_idealNorm S.F J hJ1 hJ2 r, ?_, ?_⟩
  · show r < idealNorm S.F.X J S.w
    rw [hval S.w S.hw a y hyD ha]
    exact lt_of_lt_of_le (half_lt_self ht0) (le_max_left _ _)
  · intro w₀ hO hL hc
    refine ⟨y, rfl, ?_⟩
    have h1 : r < idealNorm S.F.X J w₀ := hO
    rw [hval w₀ hL a y hyD hc, idealNorm_pow_of_mem_normSphere S hL] at h1
    rcases le_or_gt (w₀.v (S.e.ρ y)) r with h2 | h2
    · exact absurd h1 (not_lt.2 (max_le h2 (le_of_lt hn)))
    · exact h2

end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.AffineChartEvaluation
