import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ProductCharts.NormalizedBlowupProductCharts.IdealNormBoundHypotheses
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.SeparatedModels
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.OpenUnitBallIdeal
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.GaussNormProperties
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.AscendingCharts.BlowupProjection
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.EvaluationAtCenter NNReal
universe u
namespace ClosedBallNormBound
namespace CenterOfChartLift
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {Vp : PerfectCompleteValuation p O} {m : ℕ} {t : Fin m → k}
theorem le_of_mem_spec {A R : Subalgebra k K} (h : R ∈ spec A) : A ≤ R := by
  obtain ⟨q, -, rfl⟩ := h
  exact fun x hx => Algebra.subset_adjoin (Or.inl hx)

theorem mem_of_mem_idealSheaf_of_isCoherentIdeal {V : PointSpace k K} {J : IdealSheaf k K} (hV : ∀ R ∈ V, ∃ A : Subalgebra k K, Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart A ∧ R ∈ spec A ∧ spec A ⊆ V)
    (hJ : IsCoherentIdeal V J) {R : Subalgebra k K} (hR : R ∈ V) {f : K} (hf : f ∈ J R) : f ∈ R := by
  obtain ⟨A, hA, hRA, hAV⟩ := hV R hR
  obtain ⟨S, -, hSA, -, hS⟩ := hJ A hA hAV
  rw [hS R hRA] at hf
  have hSR : S ⊆ (R : Set K) := fun x hx => le_of_mem_spec hRA (hSA hx)
  have h2 : Submodule.span R S ≤ Subalgebra.toSubmodule (Algebra.ofId R K).range := by
    refine Submodule.span_le.2 fun x hx => ?_
    exact ⟨⟨x, hSR hx⟩, rfl⟩
  obtain ⟨y, hy⟩ := h2 hf
  rw [← hy]; exact y.2

theorem exists_mem_spec_isCenter_of_isChartLift {π : IdealSheaf k K} {V : PointSpace k K} {c : ZariskiChart p π V} {Q : UntiltPoint Vp k K t}
    {j' : c.S →+* WittVector p O} {τ' : Fin c.n → O} (hL : IsChartLift c (AlgHom.id k K) Q j' τ') :
    ∃ R ∈ spec c.A, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsCenter Q R :=
  ⟨_, ⟨_, inferInstance, rfl⟩, isCenter_localizationAt_openUnitBallIdeal_of_isChartLift (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GaussNormBallPoints.untiltFieldIsValued Vp) hL
    (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.liftEquationIsDistinguished Vp c.n c.S c.C j' τ' hL.2.1)⟩
end CenterOfChartLift
open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.AscendingCharts.BlowupProjection.ClosedBallNormBound.CenterOfChartLift in
theorem normLeIdealNormOfMemChart (k K : Type u) [CommRing k] [Field K] [Algebra k K] {p : ℕ} [Fact p.Prime] {O : Type u}
    [CommRing O] [CharP O p] [PerfectRing O p] {m : ℕ} (t : Fin m → k) (Vp : PerfectCompleteValuation p O) : NormLeIdealNormOfMemChart k K t Vp := by
  intro π V J₁ c Q j' τ' hV hJ hL a s hs ha
  obtain ⟨R, hRc, hcR⟩ := exists_mem_spec_isCenter_of_isChartLift hL
  have hbdd : BddAbove {x | ∃ R ∈ V, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsCenter Q R ∧ ∃ f ∈ J₁ R, x = Q.seminorm f} := by
    refine ⟨1, ?_⟩
    rintro x ⟨R₁, hR₁, hc₁, f, hf, rfl⟩
    exact (hc₁.2 f (CenterOfChartLift.mem_of_mem_idealSheaf_of_isCoherentIdeal hV hJ hR₁ hf)).1
  rw [← seminorm_eq_of_isChartLift (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GaussNormBallPoints.untiltFieldIsValued Vp) hL a s hs]
  exact le_csSup hbdd ⟨R, c.sub hRc, hcR, _, ha R hRc, rfl⟩
open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.AscendingCharts.BlowupProjection.ClosedBallNormBound.CenterOfChartLift in
theorem idealNormLeOfChartBound (k K : Type u) [CommRing k] [Field K] [Algebra k K] {p : ℕ} [Fact p.Prime] {O : Type u}
    [CommRing O] [CharP O p] [PerfectRing O p] {m : ℕ} (t : Fin m → k) (Vp : PerfectCompleteValuation p O) : IdealNormLeOfChartBound k K t Vp := by
  intro π V J₁ c Q j' τ' huniq hJ hL B hB hsB
  have hC : UntiltFieldIsValued Vp := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GaussNormBallPoints.untiltFieldIsValued Vp
  obtain ⟨Rc, hRc, hcRc⟩ := exists_mem_spec_isCenter_of_isChartLift hL
  obtain ⟨S, -, hSA, -, hS⟩ := hJ c.A c.chart c.sub
  have hSeminormLe : ∀ g ∈ S, Q.seminorm g ≤ B := by
    intro g hg
    obtain ⟨s, hs⟩ := exists_toQuotient_eq_mk c ⟨g, hSA hg⟩
    refine (seminorm_eq_of_isChartLift hC hL ⟨g, hSA hg⟩ s hs).trans_le (hsB _ s hs fun R hR => ?_)
    rw [hS R hR]
    exact Submodule.subset_span hg
  unfold Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm
  refine Real.sSup_le ?_ hB
  rintro x ⟨R, hRV, hcR, f, hf, rfl⟩
  obtain rfl : R = Rc := huniq R hRV Rc (c.sub hRc) hcR hcRc
  rw [hS R hRc] at hf
  exact (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.MoveInvariantSeminorm.seminorm_le_of_mem_spanIn hC Q hcR (fun g hg => CenterOfChartLift.le_of_mem_spec hRc (hSA hg)) B hB hSeminormLe f hf).2
end ClosedBallNormBound
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.AscendingCharts.BlowupProjection
