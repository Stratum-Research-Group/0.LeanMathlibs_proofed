import Desingularization.LogResolution.ResolutionOverIntegers.Complements.NormalizedBlowupCharts.BlowupChartPropositions
import Desingularization.LogResolution.ResolutionOverIntegers.Complements.NormalizedBlowupCharts.RegularLocalRingQuotient
import Mathlib
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ChartAxiomsOfNoetherian
import Desingularization.LogResolution.ResolutionOverIntegers.ProjectiveModels.RegularLocalRingNormal
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.NodeChartRegularity
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization MvPolynomial IsLocalRing
universe u

variable {Λ : Type u} [CommRing Λ] [IsDomain Λ] {KY : Type u} [Field KY] [Algebra Λ KY] [FaithfulSMul Λ KY]

theorem isUnitIn_mul {R : Subalgebra Λ KY} {a b : KY} (ha : IsUnitIn R a) (hb : IsUnitIn R b) : IsUnitIn R (a * b) := by
  refine ⟨R.mul_mem ha.1 hb.1, mul_ne_zero ha.2.1 hb.2.1, ?_⟩
  rw [mul_inv]
  exact R.mul_mem ha.2.2 hb.2.2

theorem isUnitIn_pow {R : Subalgebra Λ KY} {a : KY} (ha : IsUnitIn R a) (n : ℕ) : IsUnitIn R (a ^ n) := by
  refine ⟨R.pow_mem ha.1 n, pow_ne_zero n ha.2.1, ?_⟩
  rw [← inv_pow]
  exact R.pow_mem ha.2.2 n

theorem isRegularLocalRing_of_mem_spec [IsNoetherianRing Λ] {B R : Subalgebra Λ KY} (hr : IsRegularRing B) (hR : R ∈ spec B) :
    IsRegularLocalRing R := by
  have hB := chartAxioms_of_isNoetherianRing Λ
  have hle : B ≤ R := ((hB.spec_iff).1 hR).2.1
  obtain ⟨P, hP, -, -, hloc⟩ := hB.atPrime hle hR
  let _ : Algebra B R := (Subalgebra.inclusion hle).toRingHom.toAlgebra
  have : IsLocalization.AtPrime R P := hloc
  have hl : IsRegularLocalRing (Localization.AtPrime P) := hr.isRegularLocalRing_localization P
  exact IsRegularLocalRing.of_ringEquiv (R := Localization.AtPrime P)
    (IsLocalization.algEquiv P.primeCompl (Localization.AtPrime P) R).toRingEquiv

end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.NodeChartRegularity
