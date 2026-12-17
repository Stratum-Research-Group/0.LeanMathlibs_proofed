import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.BaseDatum
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.PullbackFormIdealSpan
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.PullbackFormIdeal
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.StandardChartRatio
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.CenteredChartLifts
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.UniformCokernelBound
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.CotangentCokernelBound
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.JacobianMinorLowerBound
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.DefiningForms
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.NextFrameWithOrder
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.GaussExtension
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.SliceSncGeneralization
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.HomogeneousSections
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.DivisorConstruction
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.SliceClosure
import Desingularization.LogResolution.ResolutionOverIntegers.Complements.LogCoordinateCharts.SliceVanishing
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.SpanInMonotone end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.SpanInMonotone
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.AmbientChart end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.AmbientChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.PullbackFormIdeal end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.PullbackFormIdeal


namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction
open Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.AmbientChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.PullbackFormIdeal Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.SpanInMonotone 
universe u

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.formIdealVanishesAtGenericPoint (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p]
  (red : Λ →+* κ) {e m : ℕ} (s : Fin e → Λ) (t : Fin m → Λ) (φ : Λ →+* Λ) : FormIdealVanishesAtGenericPoint Λ p κ red s t φ := by
  intro hFrobeniusLiftBase
  haveI := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.BaseDatum.HasBaseDatum.of_frobeniusLiftBase hFrobeniusLiftBase
  haveI := hFrobeniusLiftBase.isDomain
  haveI := hFrobeniusLiftBase.isNoetherianRing_of_frobeniusLiftBase
  haveI := hFrobeniusLiftBase.charZero
  intro D P R _ hRη
  let M : Submodule P.η D.Hp.K := Submodule.span P.η {P.f}
  have hP := D.fd.hom ⟨D.j, D.hj⟩
  obtain ⟨a0, ha0⟩ := exists_index_residueMap_coordinate_div_mem D.ym D.xm.mem
  have hu0 : algebraMap D.H.K D.Hp.K (D.ym.ρ (formQuotientByCoordinatePow D.ym hP a0 (ratio_mem_domain D.ym ha0))) ∈ M := by
    have h1 : D.ym.ρ (formQuotientByCoordinatePow D.ym hP a0 (ratio_mem_domain D.ym ha0)) ∈ pullbackFormIdeal D.ym D.fd.d (D.fd.P ⟨D.j, D.hj⟩) D.xm.η := by
      rw [pullbackFormIdeal_eq_span_dehomogenize D.ym hP D.xm.mem ha0]; exact Submodule.subset_span rfl
    have hdom : Dominates (comapBase (K := D.H.K) P.ξ) D.xm.η := by
      rw [P.ξover]; exact ⟨le_rfl, subset_rfl⟩
    have hin : D.ym.ρ (formQuotientByCoordinatePow D.ym hP a0 (ratio_mem_domain D.ym ha0)) ∈ {f | ∃ R ∈ D.H.F.X, Dominates (comapBase (K := D.H.K) P.ξ) R ∧
        f ∈ pullbackAlong D.S.FY.X D.ym.η D.ym.ρ (D.fd.ideal ⟨D.j, D.hj⟩) R} := ⟨D.xm.η, D.xm.mem, hdom, h1⟩
    have h2 : algebraMap D.H.K D.Hp.K (D.ym.ρ (formQuotientByCoordinatePow D.ym hP a0 (ratio_mem_domain D.ym ha0))) ∈ D.formIdeal P.ξ := by
      unfold DivisorConstructionData.formIdeal pullToExtension spanIn
      exact Submodule.subset_span (Set.mem_image_of_mem _ hin)
    rw [P.fgen] at h2
    have hfM : ({P.f} : Set D.Hp.K) ⊆ (M : Set D.Hp.K) :=
      Set.singleton_subset_iff.2 (Submodule.mem_span_singleton_self P.f)
    exact spanIn_subset_of_subset (R := P.ξ) (η := P.η) (T := {P.f}) (M := M) P.ξη hfM h2
  have hgen : ∀ R0 ∈ D.H.F.X, (∀ x ∈ R0, algebraMap D.H.K D.Hp.K x ∈ P.η) →
      ∀ g ∈ pullbackFormIdeal D.ym D.fd.d (D.fd.P ⟨D.j, D.hj⟩) R0, algebraMap D.H.K D.Hp.K g ∈ M := by
    intro R0 hR0X hR0η g hg
    obtain ⟨a, ha⟩ := exists_index_residueMap_coordinate_div_mem D.ym hR0X
    rw [pullbackFormIdeal_eq_span_dehomogenize D.ym hP hR0X ha] at hg
    have hg' : g ∈ Submodule.span R0 {D.ym.ρ (formQuotientByCoordinatePow D.ym hP a (ratio_mem_domain D.ym ha))} := hg
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 hg'
    rw [dehomogenize_eq_ratio_pow_mul D.ym hP (ratio_mem_domain D.ym ha) (ratio_mem_domain D.ym ha0), map_mul, map_pow] at hc
    obtain ⟨y, hy, hyR⟩ := ha a0
    have hy' : y = ⟨D.S.s a0 / D.S.s a, ratio_mem_domain D.ym ha a0⟩ := Subtype.ext hy
    rw [hy'] at hyR
    have hcη := hR0η _ c.2
    have hrη := hR0η _ hyR
    rw [← hc, Subalgebra.smul_def, smul_eq_mul, map_mul, map_mul, map_pow, ← mul_assoc]
    have := M.smul_mem (⟨_, mul_mem hcη (pow_mem hrη D.fd.d)⟩ : P.η) hu0
    rwa [Subalgebra.smul_def, smul_eq_mul] at this
  show D.formIdeal R ⊆ nonUnitsIn P.η
  rw [P.ηmax]
  apply spanIn_subset_of_subset hRη
  rintro _ ⟨g, ⟨R0, hR0X, hdom, hg⟩, rfl⟩
  exact hgen R0 hR0X (fun x hx => hRη (hdom.1 hx)) g hg

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction
