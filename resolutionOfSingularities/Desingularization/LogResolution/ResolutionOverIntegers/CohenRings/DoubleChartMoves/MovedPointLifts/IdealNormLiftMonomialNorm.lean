import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.MovedPointLifts.MovedPointsData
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

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BaseChartTransition.MovedPointLifts end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BaseChartTransition.MovedPointLifts

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BaseChartTransition

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.LiftSpecialization  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BaseChartTransition.MovedPointLifts NNReal

universe u

variable {k K K' : Type u} [CommRing k] [Field K] [Algebra k K] [Field K'] [Algebra k K'] [Algebra K K']
  [IsScalarTower k K K'] {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
  {mt : ℕ} {t : Fin mt → k}

set_option synthInstance.maxHeartbeats 400000 in
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BaseChartTransition.idealNormEqLiftMonomialNorm (Vp : PerfectCompleteValuation p O) (F₀ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.InvertibleBoundaryVariety k K 0 p t) (N : ℕ) {l : ℕ}
    (X' : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase F₀.toEquivariantBoundaryVariety l K') (V : PointSpace k K') : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BaseChartTransition.MovedPointLifts.IdealNormEqLiftMonomialNorm Vp F₀ N X' V := by
  intro hStd c P j τ hP hL
  have hC : UntiltFieldIsValued Vp := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GaussNormBallPoints.untiltFieldIsValued Vp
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
  have hbdd : BddAbove {y | ∃ R ∈ X'.F.X, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsCenter P R ∧ ∃ f ∈ X'.F.π R, y = P.seminorm f} := by
    refine ⟨1, ?_⟩
    rintro y ⟨R₁, hR₁, hc₁, f, hf, rfl⟩
    exact (hc₁.2 f (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.LiftSpecialization.subset_of_isCoherentIdeal X'.F.var X'.F.idl hR₁ hf)).1
  have hleX : ∀ R₁ ∈ X'.F.X, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsCenter P R₁ → ∀ f ∈ X'.F.π R₁, P.seminorm f ≤ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm X'.F.X X'.F.π P :=
    fun R₁ hR₁ hc₁ f hf => le_csSup hbdd ⟨R₁, hR₁, hc₁, f, hf, rfl⟩
  have hb0 : 0 ≤ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm X'.F.X X'.F.π P :=
    (seminorm_nonneg hC P _).trans (hleX R₀ hR₀ hc₀ _ (X'.F.pπ R₀ hR₀))
  have hpullX : ∀ f ∈ pullback X'.F.X X'.F.π R, P.seminorm f ≤ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm X'.F.X X'.F.π P := by
    refine seminorm_le_of_mem_spanIn hC P hcR.1 (fun f hf => (hcR.2 f hf).1) (hgen R hcR).1 hb0 ?_
    intro t ht
    obtain ⟨R₁, hR₁, hc₁, ht⟩ := (hgen R hcR).2 t ht
    exact hleX R₁ hR₁ hc₁ t ht
  refine le_antisymm ?_ (hpullX g hgmem)
  exact csSup_le ⟨_, R₀, hR₀, hc₀, _, X'.F.pπ R₀ hR₀, rfl⟩ (by
    rintro y ⟨R₁, hR₁, hc₁, f, hf, rfl⟩
    exact ha R₁ hR₁ hc₁ f hf)

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BaseChartTransition
