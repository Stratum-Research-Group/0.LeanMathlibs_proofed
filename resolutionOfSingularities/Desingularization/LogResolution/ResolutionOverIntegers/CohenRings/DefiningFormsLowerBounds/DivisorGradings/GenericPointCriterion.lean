import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.BaseDatum
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.ResidueAlgEquivDescent
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.BoundaryIdealAtSuccessorLevel
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.LevelFieldTranscendenceDegree
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.CompatibleGenericPointMembership
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.DefiningForms
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.NextFrameWithOrder
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.DescentAtSuccessorLevel
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.GeneralizationOfVanishingForms
import Desingularization.LogResolution.ResolutionOverIntegers.Complements.LogCoordinateCharts.MapSubalgebraDominance
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.LogCoordinateTransport end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.LogCoordinateTransport
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.ResidueDescent
open Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.LogCoordinateTransport
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
universe u

variable {Λ : Type u} [CommRing Λ]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.ResidueDescent.formIdeal_mono {KY : Type u} [Field KY] [Algebra Λ KY] {N : ℕ} {s : Fin (N + 1) → KY} {d : ℕ}
    {P : MvPolynomial (Fin (N + 1)) Λ} {R R' : Subalgebra Λ KY} (h : R ≤ R') :
    formIdeal s d P R ⊆ formIdeal s d P R' := by
  unfold formIdeal
  exact RadiusTorsor.spanIn_mono h (fun g ⟨a, ha, hg⟩ => ⟨a, fun b => h (ha b), hg⟩)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.ResidueDescent.genericPointCriterion_of_isLocalRing [IsLocalRing Λ] (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p]
    (red : Λ →+* κ) {e m : ℕ} (s : Fin e → Λ) (t : Fin m → Λ) (φ : Λ →+* Λ) :
    GeneralizationVanishingFormsEqGenericPoint Λ p κ red s t φ := by
  intro hFrobeniusLiftBase
  haveI := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.BaseDatum.HasBaseDatum.of_frobeniusLiftBase hFrobeniusLiftBase
  haveI := hFrobeniusLiftBase.isDomain
  haveI := hFrobeniusLiftBase.isNoetherianRing_of_frobeniusLiftBase
  haveI := hFrobeniusLiftBase.charZero
  intro S c d P _ hgen η' hη' hle hv
  have hB := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.BaseDatum.chartAxioms Λ
  have hvar := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.BaseDatum.varietyProperties Λ
  have hwY : S.wY.R ∈ S.FY.X := (S.near.1 (Set.mem_singleton _)).1.1
  obtain ⟨hwle, -⟩ := S.hover
  have h1 : η' ∈ spec S.wY.R := (hvar.gen S.FY.var hwY).2 ⟨hη', hwle.trans hle⟩
  have h2 : S.e.η ∈ spec S.wY.R := (hvar.gen S.FY.var hwY).2 ⟨S.e.mem, hwle⟩
  have hloc : IsLocalSubalgebra η' := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ModelProperties.isLocalSubalgebra_of_isNormalVariety hB S.FY.var hη'
  refine Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalAffineChart.eq_of_mem_spec_of_isUnitIn_iff h1 h2 fun a => ⟨fun ha => ?_, fun ha => ⟨hle ha.1, ha.2.1, hle ha.2.2⟩⟩
  by_contra hn
  have hx : (a : S.KY) ∈ {x | x ∈ S.wY.R ∧ ¬ IsUnitIn S.e.η x} := ⟨a.2, hn⟩
  rw [← hgen] at hx
  have hsub : spanIn S.wY.R (⋃ i, formIdeal S.s d (P i) S.wY.R) ⊆ nonUnitsIn η' := by
    rw [← hB.nonU_add hloc]
    apply RadiusTorsor.spanIn_mono (hwle.trans hle)
    intro x hx'
    obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hx'
    have hxw : x ∈ S.wY.R := by
      have : x ∈ spanIn S.wY.R (⋃ i, formIdeal S.s d (P i) S.wY.R) := Submodule.subset_span hx'
      rw [hgen] at this
      exact this.1
    have hxη : x ∈ η' := hwle.trans hle hxw
    exact ⟨hxη, hv i x hxη (formIdeal_mono (hwle.trans hle) hi)⟩
  exact (hsub hx).2 ha

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.ResidueDescent.le_of_dominates [IsDomain Λ] [IsLocalRing Λ] [IsNoetherianRing Λ] [CharZero Λ] [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.BaseDatum.HasBaseDatum Λ] {K : Type u} [Field K] [Algebra Λ K]
    [FaithfulSMul Λ K] {X : PointSpace Λ K} (hX : IsNormalVariety X) {RX RX' S' : Subalgebra Λ K} (hRX : RX ∈ X)
    (hRX' : RX' ∈ X) (hS : IsLocalSubalgebra S') (hle : RX ≤ S') (hd : Dominates S' RX') : RX ≤ RX' := by
  have hB := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.BaseDatum.chartAxioms Λ
  have hvar := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.BaseDatum.varietyProperties Λ
  obtain ⟨R'', ⟨hR''s, hR''d⟩, -⟩ := hB.centre hS hle
  have hR''X : R'' ∈ X := ((hvar.gen hX hRX).1 hR''s).1
  have heq : R'' = RX' := hvar.dom_eq hX hR''X hRX' hS hR''d hd
  rw [← heq]
  exact RadiusTorsor.le_of_mem_spec hR''s

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.ResidueDescent
