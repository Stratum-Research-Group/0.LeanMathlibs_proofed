import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.EvaluationAtCenter
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.FormalExpansionChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.WindowLemmaOpenBall
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltChartTheorems
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.TorusFrames.PowerSeriesQuotientEval
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.EvaluationAtCenter
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltPointOfChartLift
universe u

section
variable {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K]
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {Vp : PerfectCompleteValuation p O} {m : ℕ} {t : Fin m → Λ} {n : ℕ} {Φ : MvPowerSeries (Fin n) (WittVector p O)}

def ReadsThroughBallPoint {T : Type u} [CommRing T] (θ : T →+* MvPowerSeries (Fin n) (WittVector p O) ⧸ Ideal.span {Φ})
    (ψ : MvPowerSeries (Fin n) (WittVector p O) →ₐ[WittVector p O] WittVector p O) (Q : UntiltPoint Vp Λ K t) (x : K)
    (tt : T) : Prop :=
  ∃ hx : x ∈ Q.R, ∀ g, Ideal.Quotient.mk _ g = θ tt →
    algebraMap (UntiltRing Vp Q.ξ) (UntiltField Vp Q.ξ) (Ideal.Quotient.mk _ (ψ g)) = Q.η ⟨x, hx⟩

variable {T : Type u} [CommRing T] {θ : T →+* MvPowerSeries (Fin n) (WittVector p O) ⧸ Ideal.span {Φ}}
  {ψ : MvPowerSeries (Fin n) (WittVector p O) →ₐ[WittVector p O] WittVector p O} {Q : UntiltPoint Vp Λ K t}

theorem mk_apply_eq_of_mk_eq {ξ : WittVector p O} (hΦ : ψ Φ ∈ Ideal.span {ξ}) {g g' : MvPowerSeries (Fin n) (WittVector p O)}
    (h : Ideal.Quotient.mk (Ideal.span {Φ}) g = Ideal.Quotient.mk _ g') :
    Ideal.Quotient.mk (Ideal.span {ξ}) (ψ g) = Ideal.Quotient.mk _ (ψ g') := by
  rw [Ideal.Quotient.eq] at h ⊢
  obtain ⟨k, hk⟩ := Ideal.mem_span_singleton'.1 h
  rw [← map_sub, ← hk, map_mul]
  exact Ideal.mul_mem_left _ _ hΦ

theorem readsThroughBallPoint_congr {T' : Type u} [CommRing T'] {θ' : T' →+* MvPowerSeries (Fin n) (WittVector p O) ⧸ Ideal.span {Φ}}
    {x : K} {tt : T} {t' : T'} (hr : ReadsThroughBallPoint θ ψ Q x tt) (he : θ' t' = θ tt) : ReadsThroughBallPoint θ' ψ Q x t' :=
  ⟨hr.1, fun g hg => hr.2 g (hg.trans he)⟩

theorem eval_ne_zero_of_isUnit (hCy : UntiltFieldIsValued Vp) (hΦ : ψ Φ ∈ Ideal.span {Q.ξ}) {x : K} {tt : T}
    (hr : ReadsThroughBallPoint θ ψ Q x tt) (hu : IsUnit (θ tt)) : Q.η ⟨x, hr.1⟩ ≠ 0 := by
  obtain ⟨hx, fx⟩ := hr
  obtain ⟨g, hg⟩ := Ideal.Quotient.mk_surjective (θ tt)
  obtain ⟨u, hu'⟩ := hu
  obtain ⟨gi, hgi⟩ := Ideal.Quotient.mk_surjective (↑u⁻¹ : MvPowerSeries (Fin n) (WittVector p O) ⧸ Ideal.span {Φ})
  have e : Ideal.Quotient.mk (Ideal.span {Φ}) (g * gi) = Ideal.Quotient.mk _ 1 := by
    rw [map_mul, hg, hgi, ← hu', Units.mul_inv, map_one]
  have e2 := mk_apply_eq_of_mk_eq hΦ e
  rw [map_mul, map_one, map_one] at e2
  rw [← fx g hg]
  intro h0
  have h1 := congrArg (algebraMap (UntiltRing Vp Q.ξ) (UntiltField Vp Q.ξ)) e2
  rw [map_mul, map_mul, h0, zero_mul, map_one] at h1
  have : IsDomain (UntiltRing Vp Q.ξ) := (hCy _ Q.dist).2.1
  exact zero_ne_one h1

theorem readsThroughBallPoint_of_mul (hCy : UntiltFieldIsValued Vp) {x y : K} {s tt : T} (hy : ReadsThroughBallPoint θ ψ Q y tt) (hne : Q.η ⟨y, hy.1⟩ ≠ 0)
    (hxy : ReadsThroughBallPoint θ ψ Q (x * y) (s * tt)) (hy0 : y ≠ 0) : ReadsThroughBallPoint θ ψ Q x s := by
  have : IsDomain (UntiltRing Vp Q.ξ) := (hCy _ Q.dist).2.1
  obtain ⟨hy', fy⟩ := hy
  obtain ⟨hxy', fxy⟩ := hxy
  have hU : IsUnitIn Q.R y := by
    refine ⟨hy', hy0, ?_⟩
    by_contra hn
    exact hne ((Q.ker ⟨y, hy'⟩).2 fun hu => hn hu.2.2)
  have hx : x ∈ Q.R := by
    have : x = (x * y) * y⁻¹ := by field_simp
    rw [this]; exact Q.R.mul_mem hxy' hU.2.2
  refine ⟨hx, fun g hg => ?_⟩
  obtain ⟨gt, hgt⟩ := Ideal.Quotient.mk_surjective (θ tt)
  have e1 := fxy (g * gt) (by rw [map_mul, hg, hgt, map_mul])
  have e2 := fy gt hgt
  have e3 : Q.η ⟨x * y, hxy'⟩ = Q.η ⟨x, hx⟩ * Q.η ⟨y, hy'⟩ := map_mul Q.η ⟨x, hx⟩ ⟨y, hy'⟩
  rw [map_mul, map_mul, map_mul, e2, e3] at e1
  exact mul_right_cancel₀ hne e1

theorem seminorm_eq_untiltNorm_untiltGenerator (hCy : UntiltFieldIsValued Vp) {x : K} {tt : T} (hr : ReadsThroughBallPoint θ ψ Q x tt)
    {g : MvPowerSeries (Fin n) (WittVector p O)} (hg : Ideal.Quotient.mk _ g = θ tt) :
    Q.seminorm x = (untiltNorm Vp Q.ξ (ψ g) : ℝ) := by
  obtain ⟨hx, fr⟩ := hr
  unfold UntiltPoint.seminorm; rw [dif_pos hx, ← fr g hg]
  obtain ⟨h1, -, -, -, -, halg, -⟩ := hCy Q.ξ Q.dist
  rw [halg, h1]

theorem eval_ne_zero_of_seminorm_ne_zero (hCy : UntiltFieldIsValued Vp) (Q : UntiltPoint Vp Λ K t) {x : K} (hx : x ∈ Q.R) (hv : Q.seminorm x ≠ 0) :
    Q.η ⟨x, hx⟩ ≠ 0 := by
  intro h0; apply hv
  unfold UntiltPoint.seminorm; rw [dif_pos hx, h0]
  obtain ⟨-, -, -, -, hz, -, -⟩ := hCy Q.ξ Q.dist
  rw [(hz 0).2 rfl]; rfl

end

section
variable {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K]
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {π : IdealSheaf Λ K} {U : PointSpace Λ K} (c : ZariskiChart p π U)
variable {J : c.S →+* MvPowerSeries (Fin c.n) (WittVector p O)} {r π₀ : O} {h : MvPowerSeries (Fin c.n) (WittVector p O)}

noncomputable def chartRingToDistinguishedQuotient (J : c.S →+* MvPowerSeries (Fin c.n) (WittVector p O)) (r π₀ : O)
    (h : MvPowerSeries (Fin c.n) (WittVector p O)) :
    c.S →+* MvPowerSeries (Fin c.n) (WittVector p O) ⧸ Ideal.span {distinguishedPowerSeries π₀ (rescaleByTeichmuller r h)} :=
  (Ideal.Quotient.mk _).comp ((rescaleByTeichmuller r).comp J)

theorem chartRingToDistinguishedQuotient_eq_zero_of_mem_span (hJ : J (c.C.definingEquation p) = distinguishedPowerSeries π₀ h) : ∀ a ∈ Ideal.span {c.C.definingEquation p}, chartRingToDistinguishedQuotient c J r π₀ h a = 0 := by
  intro a ha
  obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton'.1 ha
  rw [chartRingToDistinguishedQuotient, RingHom.comp_apply, RingHom.comp_apply, map_mul, hJ, map_mul, DistinguishedPowerSeriesRescaling.rescaleByTeichmuller_distinguishedPowerSeries,
    Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)

noncomputable def chartToDistinguishedQuotient (hJ : J (c.C.definingEquation p) = distinguishedPowerSeries π₀ h) :
    c.A →+* MvPowerSeries (Fin c.n) (WittVector p O) ⧸ Ideal.span {distinguishedPowerSeries π₀ (rescaleByTeichmuller r h)} :=
  (Ideal.Quotient.lift (Ideal.span {c.C.definingEquation p}) (chartRingToDistinguishedQuotient c J r π₀ h) (chartRingToDistinguishedQuotient_eq_zero_of_mem_span c hJ)).comp c.fch.ι

theorem chartToDistinguishedQuotient_eq_mk_rescale (hJ : J (c.C.definingEquation p) = distinguishedPowerSeries π₀ h) (a : c.A) (s : c.S) (hs : Ideal.Quotient.mk _ s = c.fch.ι a) :
    chartToDistinguishedQuotient c (r := r) hJ a = Ideal.Quotient.mk _ (rescaleByTeichmuller r (J s)) := by
  rw [chartToDistinguishedQuotient, RingHom.comp_apply, ← hs, Ideal.Quotient.lift_mk]
  rfl

end

section
variable {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K]
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {Vp : PerfectCompleteValuation p O} {m : ℕ} {t : Fin m → Λ}
variable {π : IdealSheaf Λ K} {U : PointSpace Λ K} (c : ZariskiChart p π U)
variable {J : c.S →+* MvPowerSeries (Fin c.n) (WittVector p O)} {r π₀ : O} {h : MvPowerSeries (Fin c.n) (WittVector p O)}
variable (hJ : J (c.C.definingEquation p) = distinguishedPowerSeries π₀ h)
  {ψ : MvPowerSeries (Fin c.n) (WittVector p O) →ₐ[WittVector p O] WittVector p O} {Q : UntiltPoint Vp Λ K t}
  {τ : Fin c.n → O}

include hJ in
theorem distinguishedPowerSeries_mem_span_untiltGenerator (hCy : UntiltFieldIsValued Vp)
    (hL : IsChartLift c (AlgHom.id Λ K) Q ((ψ.comp (DistinguishedPowerSeriesRescaling.scaleAlgHom r)).toRingHom.comp J) τ) :
    ψ (distinguishedPowerSeries π₀ (rescaleByTeichmuller r h)) ∈ Ideal.span {Q.ξ} := by
  have hFF : Ideal.Quotient.mk (Ideal.span {c.C.definingEquation p}) (c.C.definingEquation p) = c.fch.ι 0 := by
    rw [map_zero]; exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _)
  obtain ⟨hm, he⟩ := hL.2.2 0 (c.C.definingEquation p) hFF
  have h0 : Q.η ⟨_, hm⟩ = 0 := by
    have : (⟨_, hm⟩ : Q.R) = 0 := Subtype.ext (by simp)
    rw [this, map_zero]
  rw [h0] at he
  have he' := (map_eq_zero_iff _ (algebraMap_untiltRing_untiltField_injective hCy Q)).1 he
  rw [Ideal.Quotient.eq_zero_iff_mem] at he'
  convert he' using 1
  simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.comp_apply,
    DistinguishedPowerSeriesRescaling.scaleAlgHom_apply]
  rw [hJ, DistinguishedPowerSeriesRescaling.rescaleByTeichmuller_distinguishedPowerSeries]

theorem readsThroughBallPoint_chartToDistinguishedQuotient (hL : IsChartLift c (AlgHom.id Λ K) Q ((ψ.comp (DistinguishedPowerSeriesRescaling.scaleAlgHom r)).toRingHom.comp J) τ)
    (hCy : UntiltFieldIsValued Vp) (a : c.A) (s : c.S) (hs : Ideal.Quotient.mk _ s = c.fch.ι a) :
    ReadsThroughBallPoint (chartToDistinguishedQuotient c (r := r) hJ) ψ Q (a : K) a := by
  obtain ⟨hm, he⟩ := hL.2.2 a s hs
  refine ⟨hm, fun g hg => ?_⟩
  rw [chartToDistinguishedQuotient_eq_mk_rescale c hJ a s hs] at hg
  rw [mk_apply_eq_of_mk_eq (distinguishedPowerSeries_mem_span_untiltGenerator c hJ hCy hL) hg]
  have e : ((ψ.comp (DistinguishedPowerSeriesRescaling.scaleAlgHom r)).toRingHom.comp J) s = ψ (rescaleByTeichmuller r (J s)) := by
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.comp_apply,
      DistinguishedPowerSeriesRescaling.scaleAlgHom_apply]
  rw [e] at he
  exact he

noncomputable def localizationToDistinguishedQuotient (q : Ideal c.A) (hq : q.IsPrime) (hu : ∀ a : c.A, a ∉ q → IsUnit (chartToDistinguishedQuotient c (r := r) hJ a)) :
    localizationAt c.A q →+* MvPowerSeries (Fin c.n) (WittVector p O) ⧸ Ideal.span {distinguishedPowerSeries π₀ (rescaleByTeichmuller r h)} :=
  letI := algebraLocalizationAt c.A q
  haveI := isLocalization_localizationAt c.A q hq
  IsLocalization.lift (M := q.primeCompl) (g := chartToDistinguishedQuotient c (r := r) hJ) (fun y => hu y y.2)

theorem localizationToDistinguishedQuotient_algebraMap (q : Ideal c.A) (hq : q.IsPrime) (hu : ∀ a : c.A, a ∉ q → IsUnit (chartToDistinguishedQuotient c (r := r) hJ a))
    (a : c.A) : localizationToDistinguishedQuotient c hJ q hq hu ⟨a, Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltPointOfChartLift.le_localizationAt _ _ a.2⟩ = chartToDistinguishedQuotient c hJ a := by
  letI := algebraLocalizationAt c.A q
  haveI := isLocalization_localizationAt c.A q hq
  exact IsLocalization.lift_eq (M := q.primeCompl) (fun y => hu y y.2) a

theorem readsThroughBallPoint_localizationToDistinguishedQuotient (hL : IsChartLift c (AlgHom.id Λ K) Q ((ψ.comp (DistinguishedPowerSeriesRescaling.scaleAlgHom r)).toRingHom.comp J) τ)
    (hCy : UntiltFieldIsValued Vp) (q : Ideal c.A) (hq : q.IsPrime) (hu : ∀ a : c.A, a ∉ q → IsUnit (chartToDistinguishedQuotient c (r := r) hJ a))
    (x : localizationAt c.A q) : ReadsThroughBallPoint (localizationToDistinguishedQuotient c hJ q hq hu) ψ Q (x : K) x := by
  obtain ⟨a, b, hb, e⟩ := exists_mul_eq_of_mem_localizationAt c.A q hq x x.2
  obtain ⟨sa, hsa⟩ := exists_toQuotient_eq_mk c a
  obtain ⟨sb, hsb⟩ := exists_toQuotient_eq_mk c b
  have hΦ := distinguishedPowerSeries_mem_span_untiltGenerator c hJ hCy hL
  have rb : ReadsThroughBallPoint (localizationToDistinguishedQuotient c hJ q hq hu) ψ Q ((b : c.A) : K) ⟨_, Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltPointOfChartLift.le_localizationAt _ _ b.2⟩ :=
    readsThroughBallPoint_congr (readsThroughBallPoint_chartToDistinguishedQuotient c hJ hL hCy b sb hsb) (localizationToDistinguishedQuotient_algebraMap c hJ q hq hu _)
  have hne := eval_ne_zero_of_isUnit hCy hΦ rb (by rw [localizationToDistinguishedQuotient_algebraMap]; exact hu _ hb)
  have rab : ReadsThroughBallPoint (localizationToDistinguishedQuotient c hJ q hq hu) ψ Q ((x : K) * ((b : c.A) : K)) (x * ⟨_, Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltPointOfChartLift.le_localizationAt _ _ b.2⟩) := by
    rw [e]
    refine readsThroughBallPoint_congr (readsThroughBallPoint_chartToDistinguishedQuotient c hJ hL hCy a sa hsa) ?_
    rw [← localizationToDistinguishedQuotient_algebraMap c hJ q hq hu a]
    congr 1
    exact Subtype.ext e
  exact readsThroughBallPoint_of_mul hCy rb hne rab (coe_ne_zero_of_notMem hb)

end

section
variable {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K]
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {Vp : PerfectCompleteValuation p O}
variable {π : IdealSheaf Λ K} {U : PointSpace Λ K} (c : ZariskiChart p π U)
variable {J : c.S →+* MvPowerSeries (Fin c.n) (WittVector p O)} {r π₀ : O} {h : MvPowerSeries (Fin c.n) (WittVector p O)}

theorem isUnit_chartToDistinguishedQuotient_of_untiltNorm_eq_one (hv : Vp.v π₀ < 1) {j : c.S →+* WittVector p O} (hGG : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.IsFormalExpansionMap c.C j J)
    (hJ : J (c.C.definingEquation p) = distinguishedPowerSeries π₀ h) (a : c.A) (s : c.S) (hs : Ideal.Quotient.mk _ s = c.fch.ι a)
    (h1 : untiltNorm Vp (j (c.C.definingEquation p)) (j s) = 1) : IsUnit (chartToDistinguishedQuotient c (r := r) hJ a) := by
  rw [chartToDistinguishedQuotient_eq_mk_rescale c hJ a s hs]
  have h1' : untiltNorm Vp (MvPowerSeries.constantCoeff (distinguishedPowerSeries π₀ (rescaleByTeichmuller r h)))
      (MvPowerSeries.constantCoeff (rescaleByTeichmuller r (J s))) = 1 := by
    rw [← DistinguishedPowerSeriesRescaling.rescaleByTeichmuller_distinguishedPowerSeries, Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.PowerSeriesQuotientEval.constantCoeff_rescaleByTeichmuller, Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.PowerSeriesQuotientEval.constantCoeff_rescaleByTeichmuller, ← hJ, hGG.1, hGG.1]
    exact h1
  obtain ⟨w, k, hw, he⟩ := Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.powerSeriesQuotientDistinguishedIsLocal Vp c.n π₀ (rescaleByTeichmuller r h) (rescaleByTeichmuller r (J s)) hv h1'
  rw [he, map_add, map_mul, Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _), zero_mul,
    add_zero]
  exact hw.map _

end
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.EvaluationAtCenter
