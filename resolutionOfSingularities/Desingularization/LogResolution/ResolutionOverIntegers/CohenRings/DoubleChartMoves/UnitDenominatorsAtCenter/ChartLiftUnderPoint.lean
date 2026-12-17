import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.UnitDenominatorsAtCenter.UniformizerCorrespondenceConditions
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.UnitDenominatorsAtCenter.CorrespondenceModUniformizer
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.MoveBallIsometry
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.CenterOfChartLift

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.BaseMoveIdentityPrinciple
  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis NNReal
open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart (PerfectCompleteValuation IsDistinguished MonicPolynomialsHaveRoots UntiltField UntiltRing untiltNorm untiltFieldNorm UntiltFieldIsValued UntiltNormIsValuation)

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {Vp : PerfectCompleteValuation p O} {Λ kb : Type u} [CommRing Λ] [Field kb] {red : Λ →+* kb} {mt : ℕ} {t : Fin mt → Λ}
  {K₀ KV : Type u} [Field K₀] [Algebra Λ K₀] [Field KV] [Algebra Λ KV] [Algebra K₀ KV] [IsScalarTower Λ K₀ KV] {l : ℕ}
  {FV : EquivariantBoundaryVariety Λ KV l} {TD : TiltProductData Vp Λ kb red KV t l FV} {ek : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.IsSurjectiveReductionWithKernel p red t} {F₀ : InvertibleBoundaryVariety Λ K₀ 0 p t} {N : ℕ}
  {X' : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase F₀.toEquivariantBoundaryVariety l KV} {V : PointSpace Λ KV}

namespace SpanCongruence

theorem sub_mem_of_sub_mem_of_isUnit {R : Type*} [CommRing R] (I : Ideal R) {X X₀ c u w₃ y₂ y₃ : R} (hu : IsUnit u)
    (h1 : X - X₀ ∈ I) (h2 : X₀ * y₂ - y₃ ∈ I) (h3 : y₂ - u ∈ I) (h4 : y₃ - w₃ ∈ I) (h5 : c * u - w₃ ∈ I) :
    X - c ∈ I := by
  have hm : (X₀ - c) * u ∈ I := by
    have := I.add_mem (I.add_mem (I.add_mem (I.mul_mem_left X₀ (I.neg_mem h3)) h2) h4) (I.neg_mem h5)
    convert this using 1; ring
  obtain ⟨u', hu'⟩ := hu.exists_right_inv
  have hc : X₀ - c ∈ I := by
    have := I.mul_mem_right u' hm
    rwa [mul_assoc, hu', mul_one] at this
  have := I.add_mem h1 hc
  rwa [sub_add_sub_cancel] at this

theorem map_sub_mem_span_of_quotient_mk_eq {A B : Type*} [CommRing A] [CommRing B] (f : A →+* B) {π x y : A}
    (h : Ideal.Quotient.mk (Ideal.span {π}) x = Ideal.Quotient.mk _ y) : f x - f y ∈ Ideal.span {f π} := by
  rw [Ideal.Quotient.eq, Ideal.mem_span_singleton] at h
  rw [Ideal.mem_span_singleton, ← map_sub]; exact map_dvd f h

end SpanCongruence

theorem exists_isChartLift_under_of_under (L L' : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions.LinkedChart TD ek F₀ N X' V) (hRA : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.CenterOfChartLift.CorrespondentsMulAgree L L') (hExistsCorrespondentOfMemChart : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.CenterOfChartLift.ExistsCorrespondentOfMemChart L) (hCE' : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.CenterOfChartLift.ExistsCorrespondentOfMemChart L')
    (hPA : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.CenterOfChartLift.UniformizerPointsAgree L L') (hDB : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.CenterOfChartLift.ExistsLocalRingDominatingCenters L L') (hLR : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.CenterOfChartLift.ConstantCoeffMulMemSpanOfLifts (Vp := Vp) (F₀ := F₀) (N := N) (X' := X') (V := V))
    (hUL : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.CenterOfChartLift.IsUnitConstantCoeffOfNormOne (Vp := Vp) (F₀ := F₀) (X' := X') (V := V))
    (hFO : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.CenterOfChartLift.ExistsFractionWithUnitDenominatorAtCenter (Vp := Vp) (F₀ := F₀) (X' := X') (V := V))
    (hCL : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.CenterOfChartLift.CenterMemSpecOfChartLift (Vp := Vp) (F₀ := F₀) (N := N) (X' := X') (V := V))
    (hDS : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.CenterOfChartLift.EqOfDominatedByLocalRing (Vp := Vp) (F₀ := F₀) (N := N) (X' := X') (V := V))
    (hTL : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TubePointsHaveLifts p F₀ X' V Vp)
    (hLN : ∀ (c : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ZariskiChart p (pullback X'.F.X X'.F.π) V) (P : UntiltPoint Vp Λ KV t) (j : c.S →+* WittVector p O)
      (τ : Fin c.n → O), P ∈ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltTube X'.F V → Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsChartLift c (AlgHom.id Λ KV) P j τ →
      (Vp.v (∏ i, τ i ^ c.C.α i) : ℝ) = Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm V (pullback X'.F.X X'.F.π) P)
    (hAC : MonicPolynomialsHaveRoots Vp) (hStd : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.StandingHypotheses p F₀ X' V Vp N) (hΛ : ExistsWittBase p red t)
    (φ : L.doubleChart.D.Rb →+* O) (φ' : L'.doubleChart.D.Rb →+* O)
    (hag : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions.AgreeOnTiltChart L L' φ φ') (h0 : φ' L'.doubleChart.D.πRb ≠ 0) (h1 : Vp.v (φ' L'.doubleChart.D.πRb) < 1)
    (P : UntiltPoint Vp Λ KV t) (j' : L'.tauData.c.S →+* WittVector p O) (τ' : Fin L'.tauData.c.n → O) (hP : P ∈ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltTube X'.F V)
    (hj' : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsChartLift L'.tauData.c (AlgHom.id Λ KV) P j' τ') (hU' : L'.LiesUnder φ' j' τ') :
    ∃ (j : L.tauData.c.S →+* WittVector p O) (τ : Fin L.tauData.c.n → O),
      Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsChartLift L.tauData.c (AlgHom.id Λ KV) P j τ ∧ L.LiesUnder φ j τ := by
  obtain ⟨R, hRV, hcen, -, hch⟩ := hTL P hP
  have hRs' : R ∈ spec L'.tauData.c.A := hCL hAC hStd red hΛ L'.tauData.c P j' τ' hj' R hRV hcen
  obtain ⟨B, hBl, hBR, R'', hR''s, hBR''⟩ := hDB hAC φ φ' hag h0 h1 P j' τ' hP hj' hU' R hRs' hcen
  have hRR : R = R'' := hDS hStd red hΛ R hRV R'' (L.tauData.c.sub hR''s) B hBl hBR hBR''
  have hRs : R ∈ spec L.tauData.c.A := hRR ▸ hR''s
  obtain ⟨j, τ, hj, hjn⟩ := hch L.tauData.c hRs
  have hjn' := hLN L'.tauData.c P j' τ' hP hj'
  have hvv : Vp.v (∏ i, τ' i ^ L'.tauData.c.C.α i) = Vp.v (∏ i, τ i ^ L.tauData.c.C.α i) := by
    have := hjn'.trans hjn.symm; exact_mod_cast this
  have hpa := hPA φ φ' hag
  refine ⟨j, τ, hj, ?_, ?_⟩
  · rw [hpa, hU'.1, hvv]
  intro s x hx
  have hdv : φ L.doubleChart.D.πRb ∣ ∏ i, τ' i ^ L'.tauData.c.C.α i :=
    Vp.dvd_of_le _ _ (by rw [hpa, hU'.1])
  have hsub : Ideal.span {∏ i, τ' i ^ L'.tauData.c.C.α i} ≤ Ideal.span {φ L.doubleChart.D.πRb} :=
    Ideal.span_singleton_le_span_singleton.mpr hdv
  obtain ⟨a, y, hay⟩ := ReductionModUniformizer.exists_sub_monomial_mul_eq_toQuotient L.tauData.c s
  have haR : (a : KV) ∈ R := by
    obtain ⟨q, -, hRq⟩ := hRs; rw [hRq]; exact Algebra.subset_adjoin (Or.inl a.2)
  obtain ⟨a₂, a₃, hfo, hv2⟩ := hFO L'.tauData.c P R hRs' hcen _ haR
  obtain ⟨s₂, hs₂⟩ := ReductionModUniformizer.exists_quotient_mk_eq_toQuotient L'.tauData.c a₂
  obtain ⟨s₃, hs₃⟩ := ReductionModUniformizer.exists_quotient_mk_eq_toQuotient L'.tauData.c a₃
  have hmul : (a : KV) * (a₂ : KV) = (a₃ : KV) := by rw [mul_comm]; exact hfo
  have hlr0 := hsub (hLR hAC hStd L.tauData.c L'.tauData.c P j τ j' τ' hP hj hj' a a₂ a₃ _ s₂ s₃ hay hs₂ hs₃ hmul)
  have hy : WittVector.constantCoeff (j (L.tauData.c.C.monomial * y)) ∈ Ideal.span {φ L.doubleChart.D.πRb} := by
    refine Ideal.span_singleton_le_span_singleton.mpr (Vp.dvd_of_le _ _ ?_) (ReductionModUniformizer.constantCoeff_monomial_mul_mem_span hj.2.1 y)
    rw [hpa, hU'.1, hvv]
  have hlr : WittVector.constantCoeff (j s) * WittVector.constantCoeff (j' s₂) - WittVector.constantCoeff (j' s₃) ∈
      Ideal.span {φ L.doubleChart.D.πRb} := by
    have := Ideal.add_mem _ hlr0 (Ideal.mul_mem_right (WittVector.constantCoeff (j' s₂)) _ hy)
    rw [map_sub, map_sub] at this
    convert this using 1; ring
  have hu := hUL hAC L'.tauData.c P j' τ' hj' a₂ s₂ hs₂ hv2
  obtain ⟨x₀, hc0⟩ := hExistsCorrespondentOfMemChart _ (ReductionModUniformizer.toZariskiSubalgebra L a).2
  obtain ⟨x₂, hc2⟩ := hCE' _ (ReductionModUniformizer.toZariskiSubalgebra L' a₂).2
  obtain ⟨x₃, hc3⟩ := hCE' _ (ReductionModUniformizer.toZariskiSubalgebra L' a₃).2
  have h1' : φ x - φ x₀ ∈ Ideal.span {φ L.doubleChart.D.πRb} :=
    SpanCongruence.map_sub_mem_span_of_quotient_mk_eq φ (hx.trans (ReductionModUniformizer.quotient_mk_eq_of_correspond_of_reduction L (ReductionModUniformizer.reduction_toZariskiChart_eq L hay) hc0).symm)
  have hιm : TD.ι (a : KV) * TD.ι (a₂ : KV) = TD.ι (a₃ : KV) := by rw [← map_mul, hmul]
  have h2' := hRA φ φ' hag _ _ _ x₀ x₂ x₃ hιm hc0 hc2 hc3
  have h3' := hU'.2 s₂ x₂ (ReductionModUniformizer.quotient_mk_eq_of_correspond_of_lift L' hs₂ hc2)
  have h4' := hU'.2 s₃ x₃ (ReductionModUniformizer.quotient_mk_eq_of_correspond_of_lift L' hs₃ hc3)
  rw [← hpa] at h3' h4'
  exact SpanCongruence.sub_mem_of_sub_mem_of_isUnit _ hu h1' h2' h3' h4' hlr

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.CenterOfChartLift
