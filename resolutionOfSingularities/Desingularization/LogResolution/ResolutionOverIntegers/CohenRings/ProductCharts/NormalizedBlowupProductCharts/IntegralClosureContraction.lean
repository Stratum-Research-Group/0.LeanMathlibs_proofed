import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ProductCharts.NormalizedBlowupProductCharts.ContractionHypotheses
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.IntegralClosureIdealCoherent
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

namespace BallRepresentatives.RestrictedVariables

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.BallRepresentatives.RestrictedVariables.aeval_map_mem_adjoin_image_union_range {kb Kb K : Type u} [Field kb] [Field Kb] [Algebra kb Kb] [Field K] [Algebra kb K] {N : ℕ}
    (ι : Kb →ₐ[kb] K) (β : Fin N → K) (A : Subalgebra kb Kb) (P : MvPolynomial (Fin N) Kb)
    (hP : ∀ d, P.coeff d ∈ A) :
    MvPolynomial.aeval β (MvPolynomial.map ι.toRingHom P) ∈
      Algebra.adjoin kb ((ι '' (A : Set Kb)) ∪ Set.range β) := by
  rw [MvPolynomial.as_sum P, map_sum, map_sum]
  refine Subalgebra.sum_mem _ fun d _ => ?_
  rw [MvPolynomial.map_monomial, MvPolynomial.aeval_monomial]
  refine Subalgebra.mul_mem _ ?_ ?_
  · exact Algebra.subset_adjoin (Set.mem_union_left _ ⟨P.coeff d, hP d, rfl⟩)
  · refine Subalgebra.prod_mem _ fun b _ => Subalgebra.pow_mem _ ?_ _
    exact Algebra.subset_adjoin (Set.mem_union_right _ ⟨b, rfl⟩)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.BallRepresentatives.RestrictedVariables.le_of_mem_spec {k K : Type u} [Field k] [Field K] [Algebra k K] {A R : Subalgebra k K}
    (h : R ∈ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.spec A) : A ≤ R := by
  obtain ⟨P, _, rfl⟩ := h
  intro x hx
  exact Algebra.subset_adjoin (Set.mem_union_left _ hx)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.BallRepresentatives.RestrictedVariables.integralClosureIdeal_eq_spanIn_contraction (hβ : ExistsStablePresentationTranslatingVars.{u}) {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
    {Vp : PerfectCompleteValuation p O} {Λ kb : Type u} [CommRing Λ] [IsLocalRing Λ] [Field kb] [CharP kb p] [Desingularization.LogResolution.FFiniteCharPos kb]
    {red : Λ →+* kb} {mt : ℕ} {t : Fin mt → Λ} {KV : Type u} [Field KV] [Algebra Λ KV] [FaithfulSMul Λ KV] {j : ℕ} {F : EquivariantBoundaryVariety Λ KV j}
    {eqv : PointSpace Λ KV → Prop} {V : PointSpace Λ KV} {Tv : IdealSheaf Λ KV} {r₀ : ℕ} {om : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.UntiltPointRel Vp Λ KV t}
    (hstd : TiltStandingHypotheses Vp red F eqv V Tv r₀ om om) (yy : TiltFrame Vp Λ kb red F V Tv r₀ om)
    (I' : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.IdealSheaf kb yy.A.K) (hSt : yy.A.IsStable I') (R'' : Subalgebra kb yy.A.K) (hR : R'' ∈ yy.A.F.X) :
    Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal R'' (I' R'') = Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal R'' (Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.spanIn R''
      (yy.ib '' {x : yy.tiltData.Kb | yy.ib x ∈ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal R'' (I' R'')})) := by
  have hB := Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.subalgebraSpec_properties kb
  obtain ⟨i, q, e, G, hRi, he, hι, hβq, hG, hdet, hEq, hst⟩ :=
    hβ p O Vp Λ kb red t KV F eqv V Tv r₀ om hstd yy I' hSt R'' hR
  have hchart := yy.D.chart i
  obtain ⟨S, hSf, hSA, hS0, hSeq⟩ := hSt.1.1 (yy.D.A i) hchart.1 hchart.2
  have hIS : I' R'' = Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.spanIn R'' S := hSeq R'' hRi
  have hAR := le_of_mem_spec hRi
  have hRb := (yy.tiltData.T.chRb _ (yy.prod.tiltChart_mem i)).1
  have hh : yy.prod.hh i ∈ Algebra.adjoin kb ((yy.ib '' ((yy.prod.tiltChart i).Rb : Set yy.tiltData.Kb)) ∪
      Set.range yy.prod.β) := by
    obtain ⟨P, hPc, hPe, _⟩ := yy.prod.hh_pol i
    rw [← hPe]
    exact aeval_map_mem_adjoin_image_union_range _ _ _ P hPc
  have hR' : R'' ∈ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.spec (productChart yy.ib yy.prod.β (yy.prod.tiltChart i).Rb (yy.prod.hh i)) := by
    rw [← yy.prod.A_eq i]
    exact hRi
  have hst' : ∀ f ∈ S, Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.HasCoeffsIn (Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal R'' S) (q.τ f) := by
    intro f hf
    have h1 := hst f (by rw [hIS]; exact Submodule.subset_span hf)
    rwa [hIS, (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.IntegralClosureProperties.spanIn_integralClosureIdeal_eq_and_idem hB).2.1] at h1
  have key := integralClosureSpanBaseOfProductChart kb yy.tiltData.Kb yy.A.K yy.ib yy.prod.β (yy.prod.tiltChart i).Rb (yy.prod.hh i) R'' S q e G
    yy.prod.indep yy.prod.gen hRb hh hR' (fun f hf => hAR (hSA hf)) hSf hS0 he hι hβq hG hdet hEq hst'
  rw [hIS, (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.IntegralClosureProperties.spanIn_integralClosureIdeal_eq_and_idem hB).2.1]
  exact key

end BallRepresentatives.RestrictedVariables

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer
