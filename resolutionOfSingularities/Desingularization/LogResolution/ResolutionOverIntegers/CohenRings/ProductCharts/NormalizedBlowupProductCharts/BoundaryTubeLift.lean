import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ProductCharts.NormalizedBlowupProductCharts.SpanInNonvanishing
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas

universe u

open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.ProductChartLift in
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.BallRepresentatives.exists_lift_of_mem_boundaryTube : BallRepresentatives.ExistsLiftOfBoundaryTubePoint.{u} := by
  intro p _ O _ _ _ Vp Λ kb _ _ _ _ _ red m t KV _ _ _ j F eqv V Tv r₀ om hstd yy I' hI wb hwb
  classical
  obtain ⟨τ, hτw⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.ProductChartLift.exists_tiltPoint_liesOver_of_mem_boundaryTube yy.tiltData hstd.2.2.2.2.2.2.1 hstd.2.2.2.2.1 hwb
  obtain ⟨z, ζ, i, hζ, hzζ, hr, -, -, -, R₀, hR₀X, hc₀, -, -⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.ProductChartLift.exists_tubeTiltPoint_isRestriction_of_mem_boundaryTube yy wb hwb τ hτw
  refine ⟨ζ, z, τ, hζ, hzζ, hr, hτw, ?_⟩
  obtain ⟨⟨hIdl, -, hCos⟩, -⟩ := hI
  have hζX : ζ.R ∈ yy.A.F.X := hζ.1
  have h1 : (1 : yy.A.K) ∈ yy.A.F.π ζ.R := hζ.2.1
  obtain ⟨r, hr1⟩ := Submodule.mem_span_singleton.1 ((yy.D.π_eq _ hζX).2 h1)
  rw [Subalgebra.smul_def, smul_eq_mul] at hr1
  have hR₀ : yy.D.T ^ yy.D.r₀ ∈ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.pullback yy.A.F.X yy.A.F.π R₀ :=
    Submodule.subset_span ⟨R₀, hR₀X, ⟨le_rfl, subset_rfl⟩, (yy.D.π_eq R₀ hR₀X).1⟩
  obtain ⟨htR, n, hn⟩ := hCos R₀ hR₀X hR₀
  have hIdealSubsetRing : ∀ R ∈ yy.A.F.X, I' R ⊆ R := by
    intro R hR
    obtain ⟨i', hi'⟩ := yy.D.cover R hR
    obtain ⟨S, -, hSA, -, hS⟩ := hIdl _ (yy.D.chart i').1 (yy.D.chart i').2
    rw [hS R hi']
    exact Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.ProductChartLift.spanIn_subset R S (fun x hx => TiltSeminormPointsCoverOfMoveRefinement.le_of_mem_spec hi' (hSA hx))
  have ht0 : yy.D.T ^ yy.D.r₀ ≠ 0 := fun h0 => by rw [h0, mul_zero] at hr1; exact zero_ne_one hr1
  have htn : (yy.D.T ^ yy.D.r₀) ^ n ∈ ζ.R := pow_mem (hc₀.1 htR) n
  have hU : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.IsUnitIn ζ.R ((yy.D.T ^ yy.D.r₀) ^ n) := by
    refine ⟨htn, pow_ne_zero n ht0, ?_⟩
    rw [← inv_pow, ← eq_inv_of_mul_eq_one_left hr1]
    exact pow_mem r.2 n
  have hv0 : ζ.v ((yy.D.T ^ yy.D.r₀) ^ n) ≠ 0 := fun h0 => (ζ.supp _ htn).1 h0 hU
  obtain ⟨f, hf, hfv⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.ProductChartLift.exists_toFun_ne_zero_of_mem_spanIn ζ R₀ hc₀.1 (I' R₀) (hIdealSubsetRing R₀ hR₀X) hn hv0
  have hbdd : BddAbove {t | ∃ R ∈ yy.A.F.X, ζ.HasCenterOn R ∧ ∃ f ∈ I' R, t = ζ.v f} :=
    ⟨1, by rintro _ ⟨R, hR, hc, f, hf, rfl⟩; exact (hc.2 f (hIdealSubsetRing R hR hf)).1⟩
  have hpos : 0 < ζ.v f := lt_of_le_of_ne (ζ.nonneg f) (Ne.symm hfv)
  show 0 < Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.idealNorm yy.A.F.X I' ζ
  exact lt_of_lt_of_le hpos (le_csSup hbdd ⟨R₀, hR₀X, hc₀, f, hf, rfl⟩)

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer
