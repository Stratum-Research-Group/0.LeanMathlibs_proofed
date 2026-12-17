import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.FramePointsOverBase
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.IdealNormPullToExtension
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.LocalSupNorm
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.BoundaryIdealNormRestriction
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.ToricChartGeneration
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.ToricChartMembership
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.UntiltTube
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.BoundaryTube
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.SeparatedBall
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.ToricChart
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.NormalVarieties
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.MonomialPointIdealNorm
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.VarietyProperties
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.GradingProperties
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.AwayToricChart
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.SpecOfAwayChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.ToricSums
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.AwayToricChart end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.AwayToricChart
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.ToricChartSeminorm end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.ToricChartSeminorm
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.LogCoordinateSeminorm end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.LogCoordinateSeminorm
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.ToricChartSupNorm end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.ToricChartSupNorm
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ToricChartLocalization end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ToricChartLocalization
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.StableNormOnToricChart
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.ToricChartSeminorm Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ToricChartLocalization
open Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.AwayToricChart (laurentMonomial)
universe u

section
variable {k K K' : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K] [Field K'] [Algebra k K']
  [FaithfulSMul k K'] [Algebra K K'] [IsScalarTower k K K']
variable {p : ℕ} [Fact p.Prime] {F₀ : EquivariantBoundaryVariety k K 0} {l : ℕ} {X' : FrameOverBase F₀ l K'}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.StableNormOnToricChart.exists_isCentredAt_spec_of_restrictsTo (hB : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms k) (hPt : ValuativePointProperties k) {c : ZariskiChart p F₀.π F₀.X} {E : Finset K'} {φ : K'}
    {w : LocalSeminorm k K'} {R' : Subalgebra k K'} (hR'A : R' ∈ spec (away (toricChart c.A (E : Set K')) φ)) (hcw : w.IsCentredAt R')
    {w0 : LocalSeminorm k K} (hres : w.RestrictsTo w0) :
    ∃ R₀ ∈ spec c.A, w0.IsCentredAt R₀ := by
  have hAR' : away (toricChart c.A (E : Set K')) φ ≤ R' := (hB.spec_iff.1 hR'A).2.1
  have hcA : ∀ a ∈ c.A, algebraMap K K' a ∈ R' := fun a ha => hAR' (algebraMap_mem_away_toricChart _ φ ha)
  have hwA : c.A ≤ w0.R := fun a ha => by rw [hres.1]; exact hcw.1 (hcA a ha)
  have hwA1 : ∀ a ∈ c.A, w0.v a ≤ 1 := fun a ha => by rw [hres.2]; exact (hcw.2 _ (hcA a ha)).1
  exact hPt.cen_ex hwA hwA1

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.StableNormOnToricChart.mem_radicalIn_and_idealNorm_eq_of_away (hB : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms k) (hPt : ValuativePointProperties k) (hM : ModelProperties k)
    {c : ZariskiChart p F₀.π F₀.X} {E : Finset K'} {φ : K'}
    (hAX : spec (away (toricChart c.A (E : Set K')) φ) ⊆ X'.F.X) :
    (∀ R' ∈ spec (away (toricChart c.A (E : Set K')) φ), ∀ f ∈ pullback X'.F.X X'.F.π R', f ∈ radicalIn R' {chartBoundaryGenerator (K' := K') c}) ∧
    ∀ w ∈ X'.F.tube (spec (away (toricChart c.A (E : Set K')) φ)), idealNorm X'.F.X X'.F.π w = w.v (chartBoundaryGenerator (K' := K') c) := by
  have hIP := Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase.idealNormPullToExtension k
  have hOL := Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase.framePointsLieOverBase_of_chartAxioms k hB
  set m0 : K := ((∏ i, c.xA i ^ c.C.α i : c.A) : K) with hm0
  have hpicm : chartBoundaryGenerator (K' := K') c = algebraMap K K' m0 := rfl
  refine ⟨fun R' hR'A f hf => ?_, fun w hw => ?_⟩
  · have hR'X := hAX hR'A
    have hAR' : away (toricChart c.A (E : Set K')) φ ≤ R' := (hB.spec_iff.1 hR'A).2.1
    have hpR : chartBoundaryGenerator (K' := K') c ∈ R' := hAR' (algebraMap_mem_away_toricChart _ φ (Subtype.prop _))
    rw [Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StrictNormalCrossingsStructure.pullback_space_eq X'.F X'.F.idl hR'X, X'.piEq R' hR'X] at hf
    obtain ⟨⟨w, hwt, -, hcw⟩, -⟩ := hM.surj (hM.self X'.F).1 hR'X
    obtain ⟨-, w0, hres, -, -⟩ := (X'.tube w).1 hwt
    obtain ⟨R₁, hR₁A, hc₁⟩ := exists_isCentredAt_spec_of_restrictsTo hB hPt hR'A hcw hres
    have hsub : Submodule.span R' ((algebraMap K K') '' {g | ∃ R ∈ F₀.X, Dominates (comapBase R') R ∧ g ∈ F₀.π R}) ≤
        Submodule.span R' {chartBoundaryGenerator (K' := K') c} := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨g, ⟨R₀, hR₀, hdom, hg⟩, rfl⟩
      have hc₀ : w0.IsCentredAt R₀ := ToricExtensionTube.isCentredAt_of_dominates hdom hres hcw
      have e : R₀ = R₁ := hPt.cen_uniq F₀.var hR₀ (c.sub hR₁A) hc₀ hc₁
      subst e
      rw [c.pi R₀ hR₁A] at hg
      obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 hg
      have hr : algebraMap K K' (r : K) ∈ R' := hdom.1 r.2
      refine Submodule.mem_span_singleton.2 ⟨⟨_, hr⟩, ?_⟩
      change algebraMap K K' (r : K) * chartBoundaryGenerator (K' := K') c = algebraMap K K' ((r : K) * m0)
      rw [map_mul]; rfl
    have hf' := hsub hf
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 hf'
    refine ⟨?_, 1, by rw [pow_one]; exact hf'⟩
    rw [← ha]; exact mul_mem a.2 hpR
  · obtain ⟨h1, h2, R', hR'A, hcw⟩ := hw
    have hwX : w ∈ X'.F.tube X'.F.X := ⟨h1, h2, R', hAX hR'A, hcw⟩
    obtain ⟨-, w0, hres, -, -⟩ := (X'.tube w).1 hwX
    obtain ⟨R₀, hR₀A, hc₀⟩ := exists_isCentredAt_spec_of_restrictsTo hB hPt hR'A hcw hres
    have hm0R : m0 ∈ R₀ := (hB.spec_iff.1 hR₀A).2.1 (Subtype.prop _)
    obtain ⟨⟨g, hg, he⟩, -⟩ := hPt.norm (W := F₀.X) (J := F₀.π) F₀.var (c.sub hR₀A) hc₀ (Set.finite_singleton _)
      (Set.singleton_nonempty _) (Set.singleton_subset_iff.2 hm0R) (c.pi R₀ hR₀A)
    rw [Set.mem_singleton_iff] at hg
    subst hg
    rw [Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.BoundaryIdealNorm.idealNorm_boundaryIdeal_eq_of_restrictsTo hIP hOL X' hwX hres, he, hres.2]
    rfl

end
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.StableNormOnToricChart
