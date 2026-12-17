import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.DivisorConstruction
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.PullbackFormIdeal
import Desingularization.LogResolution.ResolutionOverIntegers.Complements.LogCoordinateCharts.FormsZeroLocus
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.BoundaryIdealPower end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.BoundaryIdealPower
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.DivisorTorusCoordinates
open Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.BoundaryIdealPower
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
universe u
variable {Λ : Type u} [CommRing Λ] {p e m : ℕ} {t : Fin m → Λ}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.DivisorTorusCoordinates.ambientResidueMap_eq_zero_of_mem_nonUnitsIn {D : DivisorConstructionData Λ p e t} (P : DivisorPointData D) (y : P.ηY)
    (hy : algebraMap D.H.K D.Hp.K (D.ym.ρ ⟨y, P.ηYle y.2⟩) ∈ nonUnitsIn P.η) : P.ρY y = 0 := by
  obtain ⟨_, he⟩ := P.ρYeq y
  rw [he]
  exact (P.ker _).2 hy.2

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.DivisorTorusCoordinates.ambientResidueMap_eq_zero_of_mem_ideal_of_lt_level {D : DivisorConstructionData Λ p e t} (P : DivisorPointData D) (i : Fin D.c) (hi : i.val < D.j) (x : P.ηY)
    (hx : (x : D.S.KY) ∈ D.fd.ideal i P.ηY) : P.ρY x = 0 := by
  have h0 : D.ym.ρ ⟨x, P.ηYle x.2⟩ = 0 :=
    D.levelHypotheses.2.2.2.2.2.1 i hi ⟨x, P.ηYle x.2⟩ (LogCoordinateTransport.formIdeal_mono P.ηYle hx)
  apply ambientResidueMap_eq_zero_of_mem_nonUnitsIn P x
  rw [h0, map_zero]
  exact ⟨P.η.zero_mem, fun h => h.2.1 rfl⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.DivisorTorusCoordinates.ambientResidueMap_eq_zero_of_mem_ideal_level {D : DivisorConstructionData Λ p e t} (P : DivisorPointData D) (x : P.ηY)
    (hx : (x : D.S.KY) ∈ D.fd.ideal ⟨D.j, D.hj⟩ P.ηY) : P.ρY x = 0 := by
  obtain ⟨RY, hRY, hle, hloc, c, hc⟩ := PullbackFormIdeal.exists_standardChart_of_mem D.ym D.xm.mem
  have hP := D.fd.hom ⟨D.j, D.hj⟩
  have hcη : ∀ i, D.S.s i / D.S.s c ∈ D.ym.η := fun i => hle (hc i)
  have hgen : algebraMap D.H.K D.Hp.K (D.ym.ρ (PullbackFormIdeal.formQuotientByCoordinatePow D.ym hP c hcη)) ∈ spanIn P.η {P.f} := by
    have h1 : D.ym.ρ (PullbackFormIdeal.formQuotientByCoordinatePow D.ym hP c hcη) ∈
        pullbackAlong D.S.FY.X D.ym.η D.ym.ρ (D.fd.ideal ⟨D.j, D.hj⟩) D.xm.η := by
      apply Submodule.subset_span
      exact ⟨PullbackFormIdeal.formQuotientByCoordinatePow D.ym hP c hcη, RY, hRY, hle, Submodule.subset_span ⟨c, hc, rfl⟩,
        fun y hy => (hloc y hy).1, rfl⟩
    have h2 : algebraMap D.H.K D.Hp.K (D.ym.ρ (PullbackFormIdeal.formQuotientByCoordinatePow D.ym hP c hcη)) ∈ D.formIdeal P.ξ := by
      apply Submodule.subset_span
      refine ⟨_, ⟨D.xm.η, D.xm.mem, ?_, h1⟩, rfl⟩
      rw [P.ξover]; exact ⟨le_rfl, subset_rfl⟩
    rw [P.fgen] at h2
    exact spanIn_subset_spanIn_of_le P.ξη h2
  have hT : ∀ y ∈ {g | ∃ b, (∀ c, D.S.s c / D.S.s b ∈ P.ηY) ∧
      g = MvPolynomial.aeval D.S.s (D.fd.P ⟨D.j, D.hj⟩) / D.S.s b ^ D.fd.d},
      ∃ hy : y ∈ P.ηY, P.ρY ⟨y, hy⟩ = 0 := by
    rintro y ⟨b, hb, rfl⟩
    have hbη : ∀ i, D.S.s i / D.S.s b ∈ D.ym.η := fun i => P.ηYle (hb i)
    refine ⟨AmbientChart.aeval_div_pow_mem_of_forall_div_mem hP D.S.s b P.ηY hb, ambientResidueMap_eq_zero_of_mem_nonUnitsIn P _ ?_⟩
    have key : algebraMap D.H.K D.Hp.K (D.ym.ρ (PullbackFormIdeal.formQuotientByCoordinatePow D.ym hP b hbη)) ∈ spanIn P.η {P.f} := by
      rw [PullbackFormIdeal.dehomogenize_eq_ratio_pow_mul D.ym hP hbη hcη, map_mul, map_pow, map_mul, map_pow]
      obtain ⟨hr, -⟩ := P.ρYeq ⟨D.S.s c / D.S.s b, hb c⟩
      exact Submodule.smul_mem _ (⟨_, P.η.pow_mem hr _⟩ : P.η) hgen
    rw [P.ηmax]; exact key
  obtain ⟨_, h⟩ := ChartMonomial.exists_apply_eq_zero_of_mem_spanIn P.ρY hT hx
  exact h

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.DivisorTorusCoordinates

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction
open Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
universe u

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.divisorImageInZeroLocusOfForms (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p]
    (red : Λ →+* κ) {e m : ℕ} (s : Fin e → Λ) (t : Fin m → Λ) (φ : Λ →+* Λ) : DivisorImageInZeroLocusOfForms Λ p κ red s t φ := by
  intro _ D P i hi x hx
  rcases Nat.lt_or_ge i.val D.j with h | h
  · exact DivisorTorusCoordinates.ambientResidueMap_eq_zero_of_mem_ideal_of_lt_level P i h x hx
  · obtain rfl : i = ⟨D.j, D.hj⟩ := Fin.ext (show i.val = D.j by omega)
    exact DivisorTorusCoordinates.ambientResidueMap_eq_zero_of_mem_ideal_level P x hx

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction
