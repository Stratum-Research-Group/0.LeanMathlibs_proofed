import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ProductCharts.NormalizedBlowupProductCharts.LocalizedSpanPower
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

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas

universe u

namespace BallRepresentatives.RestrictedVariables.ContractionDescent

namespace LocalPowerMembership

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.BallRepresentatives.RestrictedVariables.ContractionDescent.LocalPowerMembership.isUnitIn_mul {k K : Type u} [Field k] [Field K] [Algebra k K] {R : Subalgebra k K} {x y : K}
    (hx : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.IsUnitIn R x) (hy : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.IsUnitIn R y) : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.IsUnitIn R (x * y) :=
  ⟨mul_mem hx.1 hy.1, mul_ne_zero hx.2.1 hy.2.1, by rw [mul_inv]; exact mul_mem hx.2.2 hy.2.2⟩

end LocalPowerMembership

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.BallRepresentatives.RestrictedVariables.ContractionDescent.uniformizerPowMemIdeal : UniformizerPowMemIdeal.{u} := by
  intro p _ O _ _ _ Vp Λ kb _ _ _ _ _ red m t KV _ _ _ j F eqv V Tv r₀ om hstd yy I' hSt l
  obtain ⟨S, -, hSA, -, hS⟩ := hSt.1.1 (yy.D.A l) (yy.D.chart l).1 (yy.D.chart l).2
  have hAX := (yy.D.chart l).2
  have hBR : ∀ b ∈ (yy.prod.tiltChart l).Rb, yy.ib b ∈ yy.D.A l := by
    intro b hb
    rw [yy.prod.A_eq l]
    unfold productChart
    exact Algebra.subset_adjoin (Set.mem_union_left _ (Set.mem_union_left _ ⟨b, hb, rfl⟩))
  have hxA : yy.ib (((yy.prod.tiltChart l).πRb : (yy.prod.tiltChart l).Rb) : yy.tiltData.Kb) ∈ yy.D.A l :=
    hBR _ (yy.prod.tiltChart l).πRb.2
  have hAR : ∀ q : Ideal (yy.D.A l), ∀ y ∈ yy.D.A l, y ∈ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.localizationAt (yy.D.A l) q :=
    fun q y hy => Algebra.subset_adjoin (Or.inl hy)
  have key : ∀ q : Ideal (yy.D.A l), q.IsPrime →
      yy.ib (((yy.prod.tiltChart l).πRb : (yy.prod.tiltChart l).Rb) : yy.tiltData.Kb) ∈
        yy.A.F.π (Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.localizationAt (yy.D.A l) q) := by
    intro q hq
    have hR : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.localizationAt (yy.D.A l) q ∈ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.spec (yy.D.A l) := ⟨q, hq, rfl⟩
    have hRX := hAX hR
    rw [yy.prod.π_eq _ hRX]
    refine Submodule.subset_span ⟨_, ?_, rfl⟩
    let φ : (yy.prod.tiltChart l).Rb →ₐ[kb] yy.D.A l :=
      (yy.ib.comp (yy.prod.tiltChart l).Rb.val).codRestrict (yy.D.A l) (fun b => hBR _ b.2)
    let P : Ideal (yy.prod.tiltChart l).Rb := q.comap φ
    have hP : P.IsPrime := by have := hq; infer_instance
    have hPmem : ∀ b : (yy.prod.tiltChart l).Rb, b ∈ P ↔ (⟨yy.ib b, hBR _ b.2⟩ : yy.D.A l) ∈ q :=
      fun b => Iff.rfl
    have hUq : ∀ a : yy.D.A l, a ∉ q → Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.IsUnitIn (Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.localizationAt (yy.D.A l) q) a := fun a ha =>
      not_not.1 (fun h => ha ((Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalAffineChart.mem_iff_not_isUnitIn_localizationAt hq a).2 h))
    have hNq : ∀ a : yy.D.A l, a ∈ q → ¬ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.IsUnitIn (Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.localizationAt (yy.D.A l) q) a :=
      fun a ha => (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalAffineChart.mem_iff_not_isUnitIn_localizationAt hq a).1 ha
    have hRb0 : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt (yy.prod.tiltChart l).Rb P ∈ Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec (yy.prod.tiltChart l).Rb := ⟨P, hP, rfl⟩
    have hpull := (yy.tiltData.T.chRb _ (yy.prod.tiltChart_mem l)).2.2 _ hRb0
    have hmem : ∀ y ∈ Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt (yy.prod.tiltChart l).Rb P,
        yy.ib y ∈ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.localizationAt (yy.D.A l) q := by
      intro y hy
      obtain ⟨a, b, hb, rfl⟩ := (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization.mem_localizationAt_iff hP).1 hy
      rw [map_div₀, div_eq_mul_inv]
      exact Subalgebra.mul_mem _ (hAR q _ (hBR _ a.2)) (hUq _ hb).2.2
    have hdom : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.Dominates ((Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.localizationAt (yy.D.A l) q).comap yy.ib)
        (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt (yy.prod.tiltChart l).Rb P) := by
      refine ⟨fun y hy => hmem y hy, fun y hy => ⟨hmem y hy.1, fun hU => hy.2 ?_⟩⟩
      obtain ⟨a, b, hb, rfl⟩ := (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization.mem_localizationAt_iff hP).1 hy.1
      have hb0 : (b : yy.tiltData.Kb) ≠ 0 := fun h => hb (by rw [show b = 0 from Subtype.ext h]; exact P.zero_mem)
      have hy0 : (a : yy.tiltData.Kb) / b ≠ 0 := hU.2.1
      have hUy : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.IsUnitIn (Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.localizationAt (yy.D.A l) q) (yy.ib ((a : yy.tiltData.Kb) / b)) :=
        ⟨hU.1, (map_ne_zero yy.ib).2 hy0, by rw [← map_inv₀]; exact hU.2.2⟩
      have ha : a ∉ P := by
        intro haP
        apply hNq _ ((hPmem a).1 haP)
        have e : yy.ib (a : yy.tiltData.Kb) = yy.ib ((a : yy.tiltData.Kb) / b) * yy.ib b := by
          rw [← map_mul, div_mul_cancel₀ _ hb0]
        show Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.IsUnitIn _ (yy.ib a)
        rw [e]
        exact LocalPowerMembership.isUnitIn_mul hUy (hUq _ hb)
      refine ⟨hy.1, hy0, ?_⟩
      rw [inv_div]
      exact (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization.mem_localizationAt_iff hP).2 ⟨b, a, ha, rfl⟩
    refine LocalPowerMembership.pullback_subset_pullback_of_dominates hdom ?_
    rw [hpull]
    exact Submodule.subset_span rfl
  obtain ⟨m, hm⟩ := LocalPowerMembership.exists_pow_mem_spanIn_of_forall_localizationAt hSA hxA (fun q hq _ => by
    have hR : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.localizationAt (yy.D.A l) q ∈ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.spec (yy.D.A l) := ⟨q, hq, rfl⟩
    have hRX := hAX hR
    have h1 := hSt.1.2.2 _ hRX (show _ ∈ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.pullback yy.A.F.X yy.A.F.π _ from
      Submodule.subset_span ⟨_, hRX, ⟨le_refl _, fun _ h => h⟩, key q hq⟩)
    obtain ⟨-, n, hn⟩ := h1
    rw [hS _ hR] at hn
    refine ⟨n, ?_⟩
    unfold Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.spanIn at hn ⊢
    rwa [Submodule.span_eq] at hn)
  refine ⟨m, fun R'' hR'' => ?_⟩
  rw [hS _ hR'', map_pow]
  obtain ⟨q, -, rfl⟩ := hR''
  exact Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalAffineChart.mem_span_of_le (fun y hy => hAR q y hy) hm

end BallRepresentatives.RestrictedVariables.ContractionDescent

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer
