import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ProductCharts.NormalizedBlowupProductCharts.ContractionChartHypotheses
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.IntegralClosureIdealValuativeCriterion
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.IntegralClosureIdealOperations
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.StrictLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.DoubleChartCorrespondence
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

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.BallRepresentatives.RestrictedVariables.ContractionDescent.isLocal_of_isValuation {O : Subalgebra k K} (h : Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.IsValuationSubalgebra O) : Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.IsLocalSubalgebra O := by
  intro x hx
  by_cases hx0 : x = 0
  · right; subst hx0; rw [sub_zero]; exact ⟨O.one_mem, one_ne_zero, by rw [inv_one]; exact O.one_mem⟩
  by_cases hxi : x⁻¹ ∈ O
  · left; exact ⟨hx, hx0, hxi⟩
  right
  have h1 : (1 : K) - x ≠ 0 := by
    intro e
    have : x = 1 := by linear_combination -e
    apply hxi; rw [this, inv_one]; exact O.one_mem
  refine ⟨O.sub_mem O.one_mem hx, h1, ?_⟩
  rcases h (x⁻¹ - 1) with hz | hz
  · exact absurd (by simpa using O.add_mem hz O.one_mem) hxi
  · have e1 : (x⁻¹ - 1)⁻¹ = x * (1 - x)⁻¹ := by
      field_simp
    have e2 : (1 - x)⁻¹ = 1 + x * (1 - x)⁻¹ := by
      field_simp; ring
    rw [e1] at hz
    rw [e2]; exact O.add_mem O.one_mem hz

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.BallRepresentatives.RestrictedVariables.ContractionDescent.mem_integralClosureIdeal_of_mem {R : Subalgebra k K} {I : Set K} {f : K} (hf : f ∈ I) : f ∈ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal R I := by
  refine ⟨1, fun i => if i = 1 then -f else 0, one_pos, fun i => ?_, ?_⟩
  · show (if i = 1 then -f else 0) ∈ _
    split_ifs with h
    · subst h; rw [pow_one]; exact Submodule.neg_mem _ (Submodule.subset_span hf)
    · exact Submodule.zero_mem _
  · simp

end

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.BallRepresentatives.RestrictedVariables.ContractionDescent.contraction_of_chart_properties (h1 : ChartIntegralClosureGenerators.{u}) (h2 : ValuationRingExtends.{u}) (h3 : TiltPointMemSpecChart.{u}) (h4 : ChartLeValuationRing.{u}) (h5 : SpanImageDescends.{u}) :
    ContractionLocallyFinitelyGenerated.{u} := by
  intro p _ O _ _ _ Vp Λ kb _ _ _ _ _ red m t KV _ _ _ j F eqv V Tv r₀ om hstd yy I' hSt R hRX hRZ
  have hB := Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.subalgebraSpec_properties kb
  obtain ⟨i, hi⟩ := yy.prod.cover R hRX hRZ
  have hch := yy.tiltData.T.chRb _ (yy.prod.tiltChart_mem i)
  obtain ⟨T, hTA, ⟨m, hm⟩, hTg⟩ := h1 p O Vp Λ kb red t KV F eqv V Tv r₀ om hstd yy I' hSt i
  refine ⟨(yy.prod.tiltChart i).Rb, hch.1, hi, hch.2.1, T, hTA, ?_, ?_⟩
  · intro R' hR' f hf
    rw [hch.2.2 R' hR'] at hf
    have hAR := le_of_mem_pointSpace_spec hR'
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 hf
    refine ⟨R'.mul_mem r.2 (hAR (yy.prod.tiltChart i).πRb.2), m, ?_⟩
    have e : ((r : yy.tiltData.Kb) * (((yy.prod.tiltChart i).πRb : (yy.prod.tiltChart i).Rb) : yy.tiltData.Kb)) ^ m =
        (r ^ m) • ((((yy.prod.tiltChart i).πRb : (yy.prod.tiltChart i).Rb) : yy.tiltData.Kb) ^ m) := by
      rw [mul_pow]; rfl
    show ((r : yy.tiltData.Kb) * _) ^ m ∈ _
    rw [e]
    exact Submodule.subset_span
      (Submodule.smul_mem (Submodule.span R' (T : Set yy.tiltData.Kb)) _ (Submodule.subset_span (Finset.mem_coe.2 hm)))
  · intro R'' hR'' Rb hRb hRbZ hsub hnu
    have hRbX : Rb ∈ yy.tiltData.T.Fb.X := hch.2.1 hRb
    obtain ⟨l, hl⟩ := yy.D.cover R'' hR''
    obtain ⟨Tl, -, -, hTlg⟩ := h1 p O Vp Λ kb red t KV F eqv V Tv r₀ om hstd yy I' hSt l
    have hRbl : Rb ∈ spec (yy.prod.tiltChart l).Rb := h3 p O Vp Λ kb red t KV F eqv V Tv r₀ om hstd yy l Rb hRbX R'' hl hsub hnu
    have hchl := yy.tiltData.T.chRb _ (yy.prod.tiltChart_mem l)
    have hπnu : ∀ (D : DoubleChart p Λ yy.tiltData.Kh kb yy.tiltData.Kb), Rb ∈ spec D.Rb →
        (∀ R ∈ spec D.Rb, pullback yy.tiltData.T.Fb.X yy.tiltData.T.Fb.π R = spanIn R {((D.πRb : D.Rb) : yy.tiltData.Kb)}) →
        ¬ Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn Rb ((D.πRb : D.Rb) : yy.tiltData.Kb) := by
      intro D hD hpl hu
      apply hRbZ
      rw [hpl Rb hD]
      have : (1 : yy.tiltData.Kb) = (⟨_, hu.2.2⟩ : Rb) • ((D.πRb : D.Rb) : yy.tiltData.Kb) := by
        show (1 : yy.tiltData.Kb) = _ * _
        rw [inv_mul_cancel₀ hu.2.1]
      rw [this]
      exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
    have hLR := (hB.spec_iff.1 hl).1
    have hAl := le_of_mem_spec hl
    have key : ∀ Ov : Subalgebra kb yy.A.K, Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.IsValuationSubalgebra Ov → Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.Dominates Ov R'' →
        (∀ t ∈ T, yy.ib t ∈ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.spanIn Ov (yy.ib '' (Tl : Set yy.tiltData.Kb))) ∧
        (∀ t ∈ Tl, yy.ib t ∈ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.spanIn Ov (yy.ib '' (T : Set yy.tiltData.Kb))) := by
      intro Ov hOv hdom
      let Ob : Subalgebra kb yy.tiltData.Kb := Ov.comap yy.ib
      have hOb : Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.IsValuationSubalgebra Ob := fun x => by
        rcases hOv (yy.ib x) with h | h
        · exact Or.inl h
        · exact Or.inr (by show yy.ib x⁻¹ ∈ Ov; rw [map_inv₀]; exact h)
      obtain ⟨O', hO', hO'b, hβ⟩ := h2 yy.ib yy.prod.β yy.prod.indep Ob hOb
      have htr : ∀ y : yy.tiltData.Kb, yy.ib y ∈ O' ↔ yy.ib y ∈ Ov := fun y => hO'b y
      have hnuO : ∀ x ∈ Rb, ¬ Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn Rb x → yy.ib x ∈ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.nonUnitsIn O' := by
        intro x hx hxu
        have hn : yy.ib x ∈ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.nonUnitsIn R'' := ⟨hsub x hx, hnu x hx hxu⟩
        have hn' := hdom.2 hn
        refine ⟨(htr x).2 hn'.1, fun hU => hn'.2 ⟨hn'.1, hU.2.1, ?_⟩⟩
        have h0 := hU.2.2
        rw [← map_inv₀] at h0 ⊢
        exact (htr _).1 h0
      have hinO : ∀ y ∈ Rb, yy.ib y ∈ O' := fun y hy => (htr y).2 (hdom.1 (hsub y hy))
      have hAi : yy.D.A i ≤ O' := h4 p O Vp Λ kb red t KV F eqv V Tv r₀ om hstd yy i O' hO'
        (fun y hy => hinO y (le_of_mem_pointSpace_spec hRb hy)) hβ
        (hnuO _ (le_of_mem_pointSpace_spec hRb (yy.prod.tiltChart i).πRb.2) (hπnu _ hRb hch.2.2))
      have hAl' : yy.D.A l ≤ O' := h4 p O Vp Λ kb red t KV F eqv V Tv r₀ om hstd yy l O' hO'
        (fun y hy => hinO y (le_of_mem_pointSpace_spec hRbl hy)) hβ
        (hnuO _ (le_of_mem_pointSpace_spec hRbl (yy.prod.tiltChart l).πRb.2) (hπnu _ hRbl hchl.2.2))
      have hLO := isLocal_of_isValuation hO'
      obtain ⟨Ri, ⟨hRi, hdi⟩, -⟩ := hB.centre hLO hAi
      obtain ⟨Rl, ⟨hRl, hdl⟩, -⟩ := hB.centre hLO hAl'
      have heq : Ri = Rl := yy.A.F.var.2 Ri ((yy.D.chart i).2 hRi) Rl ((yy.D.chart l).2 hRl) O' hO' hdi hdl
      subst heq
      have ei := hTg Ri hRi
      have el := hTlg Ri hRl
      have htrO : ∀ y : yy.tiltData.Kb, yy.ib y ∈ O' ↔ yy.ib y ∈ Ov := htr
      constructor
      · intro t ht
        have h0 : yy.ib t ∈ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal Ri (yy.ib '' (Tl : Set yy.tiltData.Kb)) := by
          rw [← el, ei]; exact mem_integralClosureIdeal_of_mem ⟨t, ht, rfl⟩
        exact h5 yy.ib O' Ov hO' hOv htrO Tl t (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.IntegralClosureProperties.mem_spanIn_of_mem_integralClosureIdeal h0 hO' hdi.1)
      · intro t ht
        have h0 : yy.ib t ∈ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal Ri (yy.ib '' (T : Set yy.tiltData.Kb)) := by
          rw [← ei, el]; exact mem_integralClosureIdeal_of_mem ⟨t, ht, rfl⟩
        exact h5 yy.ib O' Ov hO' hOv htrO T t (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.IntegralClosureProperties.mem_spanIn_of_mem_integralClosureIdeal h0 hO' hdi.1)
    refine ⟨fun t ht => ?_, fun x hx => ?_⟩
    · rw [hTlg R'' hl, Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.IntegralClosureProperties.mem_integralClosureIdeal_iff_forall_dominates hB hLR]
      intro Ov hOv hd
      exact (key Ov hOv hd).1 t ht
    · rw [hTlg R'' hl] at hx
      rw [Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.IntegralClosureProperties.mem_integralClosureIdeal_iff_forall_dominates hB hLR]
      intro Ov hOv hd
      have h0 := Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.IntegralClosureProperties.mem_spanIn_of_mem_integralClosureIdeal hx hOv hd.1
      refine (Submodule.span_le.2 ?_) h0
      rintro _ ⟨t, ht, rfl⟩
      exact (key Ov hOv hd).2 t ht

end BallRepresentatives.RestrictedVariables.ContractionDescent

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer
