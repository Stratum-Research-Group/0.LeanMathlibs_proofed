import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.MovedPointLifts.LiftsAndMonomialNorms
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.NaturalLifts.TubePointLifts
namespace Desingularization.LogResolution.ExistenceOfResolution.Denominators end Desingularization.LogResolution.ExistenceOfResolution.Denominators
namespace Desingularization.LogResolution.ExistenceOfResolution.Denominators.ChartLiftEstimates end Desingularization.LogResolution.ExistenceOfResolution.Denominators.ChartLiftEstimates
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity
namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.LiftSpecialization end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.LiftSpecialization

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BaseChartTransition

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.LiftSpecialization NNReal

universe u

variable (k : Type u) [CommRing k] [IsLocalRing k]

set_option synthInstance.maxHeartbeats 400000 in
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BaseChartTransition.liftMonomialNormEqIdealNorm : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BaseChartTransition.LiftMonomialNormEqIdealNorm k := by
  intro K K' _ _ _ _ _ _ _ _ p _ κ _ _ red e mt s t φ _ F₀ N l X' V O _ _ _ Vp _ _ _ hStd c P j τ hP hL
  have hC : UntiltFieldIsValued Vp := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GaussNormBallPoints.untiltFieldIsValued Vp
  obtain ⟨hPX, -, -, -⟩ := hP
  obtain ⟨W, ⟨J, -, hWJ⟩, hVW⟩ := hStd.2.2.2
  subst hWJ
  obtain ⟨R, hRc, hcR⟩ := exists_isCenter_mem_spec_of_isChartLift hC c hL
  have hRV : R ∈ V := c.sub hRc
  obtain ⟨R₀, hR₀, hd₀⟩ := exists_dominates_of_mem_normalizedBlowup (hVW.1 hRV)
  have hc₀ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsCenter P R₀ := isCenter_of_dominates P hcR hd₀
  have hgen : ∀ R' : Subalgebra k K', Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsCenter P R' →
      {f | ∃ R₁ ∈ X'.F.X, Dominates R' R₁ ∧ f ∈ X'.F.π R₁} ⊆ P.R ∧
      ∀ f ∈ {f | ∃ R₁ ∈ X'.F.X, Dominates R' R₁ ∧ f ∈ X'.F.π R₁}, ∃ R₁ ∈ X'.F.X, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsCenter P R₁ ∧ f ∈ X'.F.π R₁ := by
    intro R' hc'
    refine ⟨?_, ?_⟩
    · rintro f ⟨R₁, hR₁, hd, hf⟩
      exact hc'.1 (hd.1 (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.LiftSpecialization.subset_of_isCoherentIdeal X'.F.var X'.F.idl hR₁ hf))
    · rintro f ⟨R₁, hR₁, hd, hf⟩
      exact ⟨R₁, hR₁, isCenter_of_dominates P hc' hd, hf⟩
  set mm : c.A := ∏ i, c.xA i ^ c.C.α i with hmm
  set g : K' := (mm : K') with hg
  have hpi : pullback X'.F.X X'.F.π R = spanIn R {g} := c.pi R hRc
  have hgmem : g ∈ pullback X'.F.X X'.F.π R := by rw [hpi]; exact Submodule.subset_span rfl
  have hgR : g ∈ R := le_of_mem_spec hRc mm.2
  have ha : ∀ R₁ ∈ X'.F.X, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsCenter P R₁ → ∀ f ∈ X'.F.π R₁, P.seminorm f ≤ P.seminorm g := by
    intro R₁ hR₁ hc₁ f hf
    have e := eq_of_isCenter_of_isCenter hC X'.F.var P hR₁ hR₀ hc₁ hc₀
    subst e
    have hfm : f ∈ pullback X'.F.X X'.F.π R := Submodule.subset_span ⟨R₁, hR₁, hd₀, hf⟩
    rw [hpi] at hfm
    exact seminorm_le_of_mem_spanIn hC P hcR.1 (fun f hf => (hcR.2 f hf).1) (Set.singleton_subset_iff.2 (hcR.1 hgR))
      (seminorm_nonneg hC P g) (fun t ht => by rw [ht]) f hfm
  have hPg : P.seminorm g = (Vp.v (∏ i, τ i ^ c.C.α i) : ℝ) := seminorm_coordinate_monomial_eq hC hL
  rw [← hPg]
  have hG : IsGreatest {y | ∃ R ∈ V, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsCenter P R ∧ ∃ f ∈ pullback X'.F.X X'.F.π R, y = P.seminorm f} (P.seminorm g) := by
    refine ⟨⟨R, hRV, hcR, g, hgmem, rfl⟩, ?_⟩
    rintro y ⟨R', -, hc', f, hf, rfl⟩
    exact seminorm_le_of_mem_spanIn hC P hc'.1 (fun f hf => (hc'.2 f hf).1) (hgen R' hc').1 (seminorm_nonneg hC P g)
      (fun t ht => by obtain ⟨R₁, hR₁, hc₁, ht⟩ := (hgen R' hc').2 t ht; exact ha R₁ hR₁ hc₁ t ht) f hf
  unfold Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm
  exact hG.csSup_eq.symm

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BaseChartTransition
