import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.FrameBoundaryIdeal
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.RadiusTorsorVariety
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.StablePrincipalization end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.StablePrincipalization

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls
open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.StablePrincipalization
universe u

open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.RadiusTorsorChartPoints Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.RadiusTorsorChartPoint in
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.radiusTorsorChartExists_of_properties (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p]
    (red : Λ →+* κ) {e m : ℕ} (s : Fin e → Λ) (t : Fin m → Λ) (φ : Λ →+* Λ) (hb : ChartAxioms Λ) (hgr : GradingProperties Λ) (hv : VarietyProperties Λ) (hm : ModelProperties Λ) (hk : KrullDomainProperty Λ)
    (hnf : NormalizationFinite Λ) (hI : IdealSheafProperties Λ) (hN : NormalizedBlowupProperties Λ) : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.RadiusTorsorChartExists Λ p κ red s t φ := by
  intro hW K K₂ _ _ _ _ _ _ _ _ j F F₂ V T r₀ mm _ _ hDom hPr hr hRad hmm _ _ _ cV z hz R' hR' W' hW'v hW'R' hW'z
  haveI := hW.isDomain
  haveI := hW.isNoetherianRing_of_frobeniusLiftBase
  haveI := hW.charZero
  obtain ⟨R₀, A, m₁, m₂, hdom, hD, hR₀s, hz0⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.RadiusTorsorChartPoints.exists_radiusTorsorChart_point_over hb hv hm hk hI hN hDom hPr hr hRad (cV.sub hz) hR' hW'v hW'R' hW'z
  have hDom' := hDom
  obtain ⟨⟨W, ⟨J, hJ, rfl⟩, hVo⟩, hVne, -, hVinv, -⟩ := hDom'
  obtain ⟨hTt, hTK, -⟩ := id hRad
  set cAm : Subalgebra Λ K₂ := cV.A.map (IsScalarTower.toAlgHom Λ K K₂) with hcAm
  have hcR' : cAm ≤ R' := (map_le_of_le_comapBase (by rw [hz0]; exact RadiusTorsor.le_of_mem_spec hz)).trans hdom.1
  have hH := TorsorChart.torsorHypotheses_of_isOpenSubspace_normalizedBlowup hb hv hm hI hN F hJ hPr hVo hVne hVinv hr
  have hVp : IsNormalVariety (StablePrincipalization.radiusTorsor F V r₀ T) :=
    radiusTorsorIsVariety_of_krullDomainProperty Λ hb hgr hm hk hnf K j F _ V (frameBoundaryIdeal F) unitIdeal r₀ hH K₂ T hTt hTK
  have hV0 := hN.var hVp hmm
  have hcFG : cAm.FG := cV.chart.1.map _
  have hab := hv.above hV0.1 hcFG
  obtain ⟨A₁, hA₁, hR'A₁, hA₁sub⟩ := hab.1.2 R' ⟨hR', hcR'⟩
  refine ⟨A₁, hA₁.1, hR'A₁, fun R hR => ⟨(hA₁sub hR).1, ?_⟩⟩
  have hRloc : IsLocalSubalgebra R := (hb.pt ⟨A₁, hA₁, hR⟩).1
  obtain ⟨R₂, A₀, n₁, n₂, hD₀, -, hdRR₂, hRA₀, hpi⟩ :=
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.RadiusTorsorChartPoints.frameBoundaryIdeal_eq_span_of_mem_normalizedBlowup hb hgr hv hm hk hnf hI hN hDom hPr hr hRad (hA₁sub hR).1 hRloc
  rw [hpi]
  have hcd : cV.A ≤ comapBase (K := K) R := fun x hx => (hA₁sub hR).2 ⟨x, hx, rfl⟩
  obtain ⟨z', ⟨hz's, hdz'⟩, -⟩ := hb.centre (isLocalSubalgebra_comapBase hRloc) hcd
  have hz'loc : IsLocalSubalgebra z' := (hb.pt ⟨cV.A, cV.chart, hz's⟩).1
  have hpiz' := cV.pi z' hz's
  have hmod := hm.var (hm.isModel_blowup (hm.self F).1 hJ)
  obtain ⟨R₃, hR₃, hd3⟩ := hmod.2.2.1.1 z' (hVo.1 (cV.sub hz's))
  have hpull : pullback F.X F.π z' = spanIn z' (F.π R₃) := hI.pull_at F.var hR₃ hz'loc hd3
  have hR₂dX : comapBase (K := K) R₂ ∈ F.X := hD₀.2.2.1 hRA₀
  have h3eq : R₃ = comapBase (K := K) R₂ :=
    hv.dom_eq F.var hR₃ hR₂dX (isLocalSubalgebra_comapBase hRloc) (dominates_trans hdz' hd3) (TorsorChart.dominates_comapBase hdRR₂)
  have hF : F.π (comapBase (K := K) R₂) = spanIn _ {n₁} := (hD₀.2.2.2.2.2.2.2 _ hRA₀).1
  have hle3 : comapBase (K := K) R₂ ≤ z' := h3eq ▸ hd3.1
  have hzz : spanIn z' {n₁} = spanIn z' {((∏ i, cV.xA i ^ cV.C.α i : cV.A) : K)} := by
    rw [← hpiz']
    show _ = pullback F.X F.π z'
    rw [hpull, h3eq, hF, spanIn_spanIn_of_le hle3]
  have h1 := TorsorChart.algebraMap_mem_spanIn_image_of_le_comapBase (K' := K₂) hdz'.1 (hzz ▸ mem_spanIn_self n₁)
  have h2 := TorsorChart.algebraMap_mem_spanIn_image_of_le_comapBase (K' := K₂) hdz'.1 (hzz.symm ▸ mem_spanIn_self _)
  rw [Set.image_singleton] at h1 h2
  exact spanIn_singleton_eq_of_mem h1 h2

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls
