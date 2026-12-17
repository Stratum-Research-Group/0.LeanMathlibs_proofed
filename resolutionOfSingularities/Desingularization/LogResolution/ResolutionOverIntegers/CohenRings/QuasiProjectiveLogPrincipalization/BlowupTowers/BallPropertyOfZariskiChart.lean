import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.BallPresentation
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.AdicLiftOfQuotientChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.ChartLiftExistence
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.CommonNonzeroTilt
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.ShadowPoint
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.BallPropertyOfOrderPremises
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.LogChartOfFrobeniusLift
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.WindowMapDenominators.ConstantCoeffQuotientMap
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.ChartMapSubstitution
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.NearnessViaTeichmullerSpan
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.FormalExpansionMap
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.UntiltBallCharts
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.BallPointTheorems
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.TeichmullerApproximation
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltPointOfChartLift Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.EvaluationAtCenter
universe u

section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] {Vp : PerfectCompleteValuation p O}
theorem untiltNorm_neg {ξ : WittVector p O} (hd : IsDistinguished Vp ξ) (x : WittVector p O) :
    untiltNorm Vp ξ (-x) = untiltNorm Vp ξ x := by
  have hN := Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation Vp ξ hd
  rw [show -x = (-1) * x by ring, hN.2.1, hN.2.2.2.2.2.2.2.2.2.1 _ (isUnit_one.neg), one_mul]

theorem untiltNorm_sub_le {ξ : WittVector p O} (hd : IsDistinguished Vp ξ) (x y : WittVector p O) :
    untiltNorm Vp ξ (x - y) ≤ max (untiltNorm Vp ξ x) (untiltNorm Vp ξ y) := by
  rw [sub_eq_add_neg, ← untiltNorm_neg hd y]; exact (Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation Vp ξ hd).2.2.1 _ _

theorem untiltNorm_eq_of_untiltNorm_sub_lt {ξ : WittVector p O} (hd : IsDistinguished Vp ξ) {x y : WittVector p O}
    (h : untiltNorm Vp ξ (x - y) < untiltNorm Vp ξ y) : untiltNorm Vp ξ x = untiltNorm Vp ξ y := by
  have hN := Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation Vp ξ hd
  have h1 : untiltNorm Vp ξ x ≤ untiltNorm Vp ξ y := by
    have := hN.2.2.1 (x - y) y
    rw [sub_add_cancel] at this
    exact this.trans (max_le h.le le_rfl)
  have h2 : untiltNorm Vp ξ y ≤ untiltNorm Vp ξ x := by
    have := untiltNorm_sub_le hd x (x - y)
    rw [sub_sub_cancel] at this
    rcases le_max_iff.1 this with h3 | h3
    · exact h3
    · exact absurd (lt_of_le_of_lt h3 h) (lt_irrefl _)
  exact le_antisymm h1 h2

theorem untiltNorm_sub_teichmuller_mul_le {n : ℕ} {π₀ c0 : O} {h w0 gm gm' : MvPowerSeries (Fin n) (WittVector p O)} (hv : Vp.v π₀ < 1)
    (hc0 : c0 ≠ 0) (hw0 : IsUnit w0) (N : ℕ)
    (hrel : gm * gm' - algebraMap _ _ (WittVector.teichmuller p (c0 ^ N)) * w0 ^ N ∈ Ideal.span {distinguishedPowerSeries π₀ h})
    (x : WittVector p O) (τi : O) (wi : WittVector p O) (hwi : IsUnit wi)
    (hx : x = WittVector.teichmuller p τi * wi)
    (hcc : MvPowerSeries.constantCoeff gm - x ∈ Ideal.span {MvPowerSeries.constantCoeff (distinguishedPowerSeries π₀ h)})
    (ε : Fin n → O) (ψ : MvPowerSeries (Fin n) (WittVector p O) →ₐ[WittVector p O] WittVector p O)
    (hψ : IsOpenUnitBallPoint Vp ε ψ) : untiltNorm Vp (ψ (distinguishedPowerSeries π₀ h)) (ψ gm - x) ≤ Vp.v τi := by
  have hcN : c0 ^ N ≠ 0 := fun h0 => pow_ne_zero N (fun h1 => hc0 (Vp.eq_zero _ h1))
    (by rw [← map_pow, h0, Valuation.map_zero])
  obtain ⟨-, b, -, hQb, hPb⟩ := Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.divisorOfTeichmullerMulUnitNormConst Vp n π₀ (c0 ^ N) h gm gm' (w0 ^ N) hv hcN
    (hw0.pow N) hrel ε ψ hψ
  have hd0 : IsDistinguished Vp (MvPowerSeries.constantCoeff (distinguishedPowerSeries π₀ h)) := by
    have := Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.DistinguishedPowerSeriesLift.isDistinguished_distinguishedPowerSeries (h := h) hv (Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.ChartSchwarzLemma.constantCoeffAlgHom n)
    rwa [Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.ChartSchwarzLemma.constantCoeffAlgHom_apply] at this
  have hdψ := Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.DistinguishedPowerSeriesLift.isDistinguished_distinguishedPowerSeries (h := h) hv ψ
  have N0 := Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation Vp _ hd0
  have Nψ := Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation Vp _ hdψ
  have e1 : untiltNorm Vp (MvPowerSeries.constantCoeff (distinguishedPowerSeries π₀ h)) (x - WittVector.teichmuller p b) =
      untiltNorm Vp (MvPowerSeries.constantCoeff (distinguishedPowerSeries π₀ h)) (MvPowerSeries.constantCoeff gm - WittVector.teichmuller p b) := by
    apply N0.2.2.2.2.2.2.1
    have : x - WittVector.teichmuller p b - (MvPowerSeries.constantCoeff gm - WittVector.teichmuller p b) =
      -(MvPowerSeries.constantCoeff gm - x) := by ring
    rw [this]; exact (Ideal.neg_mem_iff _).2 hcc
  have hxb : untiltNorm Vp (MvPowerSeries.constantCoeff (distinguishedPowerSeries π₀ h)) x = Vp.v b := by
    rw [← N0.1 b]; apply untiltNorm_eq_of_untiltNorm_sub_lt hd0; rw [N0.1 b, e1]; exact hPb
  have hτb : Vp.v τi = Vp.v b := by
    rw [← hxb, hx, N0.2.1, N0.1, N0.2.2.2.2.2.2.2.2.2.1 _ hwi, mul_one]
  have hxψ : untiltNorm Vp (ψ (distinguishedPowerSeries π₀ h)) x ≤ Vp.v b := by
    rw [hx, Nψ.2.1, Nψ.1, Nψ.2.2.2.2.2.2.2.2.2.1 _ hwi, mul_one, hτb]
  have e2 : ψ gm - x = (ψ gm - WittVector.teichmuller p b) + (WittVector.teichmuller p b - x) := by ring
  rw [e2, hτb]
  refine (Nψ.2.2.1 _ _).trans (max_le hQb.le ?_)
  refine (untiltNorm_sub_le hdψ _ _).trans (max_le (by rw [Nψ.1]) hxψ)

theorem exists_sub_constantCoeff_mem_span_teichmuller {n : ℕ} {ε : Fin n → O} {ψ : MvPowerSeries (Fin n) (WittVector p O) →ₐ[WittVector p O] WittVector p O}
    (hψ : IsOpenUnitBallPoint Vp ε ψ) : ∃ ϖ : O, Vp.v ϖ < 1 ∧ ∀ ξ, IsDistinguished Vp ξ → ∀ g,
      ψ g - MvPowerSeries.constantCoeff g ∈ Ideal.span {WittVector.teichmuller p ϖ, ξ} := by
  obtain ⟨ϖ, hϖ, hle⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltNormEstimates.exists_lt_one_le_valuation Vp (Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ballRadius Vp ε) (by
    unfold Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ballRadius; exact (Finset.sup_lt_iff zero_lt_one).2 fun i _ => hψ.1 i)
  refine ⟨ϖ, hϖ, fun ξ hξ g => ((Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation Vp ξ hξ).2.2.2.1 _ _).1 (le_trans ?_ hle)⟩
  have := Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.normLeRadiusOfConstantCoeffZero Vp n (g - algebraMap _ _ (MvPowerSeries.constantCoeff g)) ε ψ ξ
    (by simp [MvPowerSeries.algebraMap_apply]) hψ hξ
  rwa [map_sub, AlgHom.commutes] at this
end

section
variable {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K]
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] {Vp : PerfectCompleteValuation p O}
  {m : ℕ} {t : Fin m → Λ}
theorem seminorm_nonneg (P : UntiltPoint Vp Λ K t) (x : K) : 0 ≤ P.seminorm x := by
  unfold UntiltPoint.seminorm; split_ifs
  · exact NNReal.coe_nonneg _
  · exact le_rfl
theorem mem_boundaryMonoid_of_subset_spanIn {π : IdealSheaf Λ K} {R : Subalgebra Λ K} {m : K}
    (hmR : m ∈ R) (hm0 : m ≠ 0) (hsub : π R ⊆ spanIn R {m}) : m ∈ boundaryMonoid π R :=
  ⟨hmR, hm0, fun f hf => ⟨Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.LocalizedUntiltPoint.spanIn_subset_of_subset (Set.singleton_subset_iff.2 hmR) (hsub hf), 1,
    by rw [pow_one]; exact hsub hf⟩⟩
theorem isUnit_of_not_mem_of_isCenter {n : ℕ} {π₀ : O} {h : MvPowerSeries (Fin n) (WittVector p O)} (hv : Vp.v π₀ < 1)
    (B : Subalgebra Λ K) (θ : B →+* MvPowerSeries (Fin n) (WittVector p O) ⧸ Ideal.span {distinguishedPowerSeries π₀ h}) (P : UntiltPoint Vp Λ K t)
    (hPξ : Ideal.span {P.ξ} = Ideal.span {MvPowerSeries.constantCoeff (distinguishedPowerSeries π₀ h)})
    (hRP : ∀ b : B, ReadsThroughBallPoint θ (Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.ChartSchwarzLemma.constantCoeffAlgHom n) P (b : K) b) (q : Ideal B) (hcP : IsCenter P (localizationAt B q)) :
    ∀ s : B, s ∉ q → IsUnit (θ s) := by
  have hPξ' : Ideal.span {P.ξ} = Ideal.span {Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.ChartSchwarzLemma.constantCoeffAlgHom n (distinguishedPowerSeries π₀ h)} := hPξ
  intro s hs
  have hv1 := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.BallSeminorm.seminorm_eq_one_of_isUnitIn hcP (Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.ChartLocalization.isUnitIn_localizationAt B q hs)
  obtain ⟨g, hg⟩ := Ideal.Quotient.mk_surjective (θ s)
  rw [seminorm_eq_untiltNorm_of_span_eq (hRP s) hPξ' hg] at hv1
  have h1 : untiltNorm Vp (MvPowerSeries.constantCoeff (distinguishedPowerSeries π₀ h)) (MvPowerSeries.constantCoeff g) = 1 := by
    exact_mod_cast hv1
  obtain ⟨w, k, hw, he⟩ := Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.powerSeriesQuotientDistinguishedIsLocal Vp n π₀ h g hv h1
  rw [← hg, he, map_add, map_mul, Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _),
    zero_mul, add_zero]
  exact hw.map _
theorem exists_mul_sub_teichmuller_pow_mem_span {n : ℕ} {π₀ : O} {h : MvPowerSeries (Fin n) (WittVector p O)}
    (B : Subalgebra Λ K) (q : Ideal B) (hq : q.IsPrime)
    (θ : B →+* MvPowerSeries (Fin n) (WittVector p O) ⧸ Ideal.span {distinguishedPowerSeries π₀ h}) (hu : ∀ s : B, s ∉ q → IsUnit (θ s))
    (π : IdealSheaf Λ K) (xa : B) (c0 : O) (w0 : MvPowerSeries (Fin n) (WittVector p O))
    (hθxa : θ xa = Ideal.Quotient.mk _ (algebraMap _ _ (WittVector.teichmuller p c0) * w0))
    (hxaπ : (xa : K) ∈ π (localizationAt B q)) (m : K) (hm : m ∈ boundaryMonoid π (localizationAt B q))
    (gm : MvPowerSeries (Fin n) (WittVector p O)) (hgm : Ideal.Quotient.mk _ gm = Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.DistinguishedPowerSeriesLift.liftLocalization B q hq θ hu ⟨m, hm.1⟩) :
    ∃ (gm' : MvPowerSeries (Fin n) (WittVector p O)) (N : ℕ),
      gm * gm' - algebraMap _ _ (WittVector.teichmuller p (c0 ^ N)) * w0 ^ N ∈ Ideal.span {distinguishedPowerSeries π₀ h} := by
  have hmR := hm.1
  have hrad := hm.2.2
  obtain ⟨-, N, hN⟩ := hrad hxaπ
  obtain ⟨m', hm'R, hm'e⟩ := Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.PresentationSeminorm.exists_eq_mul_of_mem_spanIn_singleton hN
  obtain ⟨gm', hgm'⟩ := Ideal.Quotient.mk_surjective (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.DistinguishedPowerSeriesLift.liftLocalization B q hq θ hu ⟨m', hm'R⟩)
  refine ⟨gm', N, ?_⟩
  rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, sub_eq_zero, map_mul, hgm, hgm', ← map_mul]
  have e : (⟨m, hmR⟩ : localizationAt B q) * ⟨m', hm'R⟩ = ⟨xa, Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltPointOfChartLift.le_localizationAt _ _ xa.2⟩ ^ N := by
    apply Subtype.ext
    push_cast
    rw [hm'e, mul_comm]
  rw [e, map_pow, Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.DistinguishedPowerSeriesLift.liftLocalization_apply, hθxa, ← map_pow]
  congr 1
  rw [mul_pow, ← map_pow (algebraMap (WittVector p O) (MvPowerSeries (Fin n) (WittVector p O))),
    ← map_pow (WittVector.teichmuller p)]

theorem sub_mem_span_untiltGenerator_of_readsThroughBallPoint (hCy : UntiltFieldIsValued Vp) {π : IdealSheaf Λ K} {U : PointSpace Λ K} (c : ZariskiChart p π U) {X : UntiltPoint Vp Λ K t}
    {j : c.S →+* WittVector p O} {τ : Fin c.n → O} (hL : IsChartLift c (AlgHom.id Λ K) X j τ)
    (hsp : Ideal.span {j (c.C.definingEquation p)} = Ideal.span {X.ξ}) (hlt : X.seminorm ((∏ i, c.xA i ^ c.C.α i : c.A) : K) < 1)
    {n : ℕ} {Φ : MvPowerSeries (Fin n) (WittVector p O)}
    (ψ : MvPowerSeries (Fin n) (WittVector p O) →ₐ[WittVector p O] WittVector p O) (hΦ : ψ Φ ∈ Ideal.span {X.ξ})
    {T : Type u} [CommRing T] (θ : T →+* MvPowerSeries (Fin n) (WittVector p O) ⧸ Ideal.span {Φ}) (ι' : c.A → T)
    (hr : ∀ a : c.A, ReadsThroughBallPoint θ ψ X (a : K) (ι' a))
    (σ : c.S →+* MvPowerSeries (Fin n) (WittVector p O) ⧸ Ideal.span {Φ})
    (hσ : ∀ (a : c.A) s, Ideal.Quotient.mk _ s = c.fch.ι a → σ s = θ (ι' a)) (hF : σ (c.C.definingEquation p) = 0) :
    ∀ s g, Ideal.Quotient.mk _ g = σ s → ψ g - j s ∈ Ideal.span {X.ξ} := by
  obtain ⟨h1, hdom, -, -, -, h6, -⟩ := hCy X.ξ X.dist
  have hN := Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation Vp X.ξ X.dist
  let G : c.S →+* WittVector p O ⧸ Ideal.span {X.ξ} :=
    (Ideal.Quotient.lift (Ideal.span {Φ}) ((Ideal.Quotient.mk _).comp ψ.toRingHom) (fun a ha => by
      obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton'.1 ha
      exact Ideal.Quotient.eq_zero_iff_mem.2 (by
        simpa using Ideal.mul_mem_left _ (ψ b) hΦ))).comp σ
  have hG : ∀ s g, Ideal.Quotient.mk _ g = σ s → G s = Ideal.Quotient.mk _ (ψ g) := fun s g hg => by
    simp only [G, RingHom.comp_apply, ← hg, Ideal.Quotient.lift_mk]; rfl
  let J : c.S →+* WittVector p O ⧸ Ideal.span {X.ξ} := (Ideal.Quotient.mk _).comp j
  have hA : ∀ (a : c.A) s, Ideal.Quotient.mk _ s = c.fch.ι a → G s = J s := fun a s hs => by
    obtain ⟨g, hg⟩ := Ideal.Quotient.mk_surjective (σ s)
    obtain ⟨hm, e2⟩ := hL.2.2 a s hs
    rw [hG s g hg]
    exact IsFractionRing.injective _ (UntiltField Vp X.ξ) (((hr a).2 g (hg.trans (hσ a s hs))).trans e2.symm)
  have hxι : Ideal.Quotient.mk _ c.C.monomial = c.fch.ι (∏ i, c.xA i ^ c.C.α i) := by
    simp [StrictLogChart.monomial, map_prod, map_pow, c.hx]
  have hx1 : untiltNorm Vp X.ξ (j c.C.monomial) < 1 := by
    obtain ⟨hm, e2⟩ := hL.2.2 _ _ hxι
    unfold UntiltPoint.seminorm at hlt
    rw [dif_pos (show ((∏ i, c.xA i ^ c.C.α i : c.A) : K) ∈ X.R from hm)] at hlt
    have e3 : untiltFieldNorm Vp X.ξ (X.η ⟨_, hm⟩) = untiltNorm Vp X.ξ (j c.C.monomial) := by rw [← e2, h6, h1]
    rw [← e3]; exact_mod_cast hlt
  have hDefiningEqZero : G (c.C.definingEquation p) = 0 := by simp only [G, RingHom.comp_apply, hF, map_zero]
  have hJF : J (c.C.definingEquation p) = 0 := Ideal.Quotient.eq_zero_iff_mem.2 (hsp ▸ Ideal.mem_span_singleton_self _)
  intro s g hg
  have hb : ∀ M : ℕ, untiltNorm Vp X.ξ (ψ g - j s) ≤ untiltNorm Vp X.ξ (j c.C.monomial) ^ M := fun M => by
    obtain ⟨r, y, hy⟩ := (c.fch.modπ M).1 s
    obtain ⟨s0, hs0⟩ := Ideal.Quotient.mk_surjective (c.fch.ι r)
    rw [← hs0, ← map_sub, Ideal.Quotient.eq] at hy
    obtain ⟨z, hz⟩ := Ideal.mem_span_singleton'.1 hy
    have es : s = s0 + c.C.monomial ^ M * y + z * c.C.definingEquation p := by rw [hz]; ring
    obtain ⟨y', hy'⟩ := Ideal.Quotient.mk_surjective (G y)
    have e1 : Ideal.Quotient.mk (Ideal.span {X.ξ}) (ψ g - j s) = Ideal.Quotient.mk _ (j c.C.monomial ^ M * (y' - j y)) := by
      have : G s - J s = J c.C.monomial ^ M * (G y - J y) := by
        rw [es]; simp only [map_add, map_mul, map_pow, hDefiningEqZero, hJF, hA r s0 hs0, hA _ _ hxι]; ring
      rw [map_sub, ← hG s g hg, map_mul, map_pow, map_sub, hy']; exact this
    rw [hN.2.2.2.2.2.2.1 _ _ (Ideal.Quotient.eq.1 e1), hN.2.1]
    have hp : ∀ k : ℕ, untiltNorm Vp X.ξ (j c.C.monomial ^ k) = untiltNorm Vp X.ξ (j c.C.monomial) ^ k := fun k => by
      induction k with
      | zero => rw [pow_zero, pow_zero]; exact hN.2.2.2.2.2.2.2.2.2.1 _ isUnit_one
      | succ k ih => rw [pow_succ, pow_succ, hN.2.1, ih]
    rw [hp]; exact mul_le_of_le_one_right' (hN.2.2.2.2.2.1 _)
  exact (hN.2.2.2.2.1 _).1 (le_antisymm (ge_of_tendsto' (NNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hx1) hb) zero_le)

theorem exists_chartRing_hom_extending_of_mem_spanIn {π : IdealSheaf Λ K} {U : PointSpace Λ K} (c : ZariskiChart p π U) {R : Subalgebra Λ K} (hA : c.A ≤ R) {n : ℕ}
    {Φ : MvPowerSeries (Fin n) (WittVector p O)} (θ : R →+* MvPowerSeries (Fin n) (WittVector p O) ⧸ Ideal.span {Φ})
    (hΦ : IsDistinguished Vp (MvPowerSeries.constantCoeff Φ)) {c0 : O} (hc0 : c0 ≠ 0) (hc0v : Vp.v c0 < 1) (xa : R)
    (w0 : MvPowerSeries (Fin n) (WittVector p O))
    (hθ : θ xa = Ideal.Quotient.mk _ (algebraMap _ _ (WittVector.teichmuller p c0) * w0))
    (hx : ((∏ i, c.xA i ^ c.C.α i : c.A) : K) ∈ spanIn R {(xa : K)}) :
    ∃ σ : c.S →+* MvPowerSeries (Fin n) (WittVector p O) ⧸ Ideal.span {Φ},
      (∀ (a : c.A) s, Ideal.Quotient.mk _ s = c.fch.ι a → σ s = θ ⟨a, hA a.2⟩) ∧ σ (c.C.definingEquation p) = 0 := by
  have := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BallPointReading.ConstantCoeffQuotient.isAdicComplete_map_idealOfConstAndVars Vp Φ hΦ c0 hc0 hc0v
  obtain ⟨σb, hσb⟩ := AdicCompleteLift.exists_lift_quotientChart_of_isAdicComplete c.fch
    ((WeightedFiltrationFrobeniusLift.idealOfConstAndVars n (WittVector.teichmuller p c0)).map (Ideal.Quotient.mk (Ideal.span {Φ})))
    (θ.comp (Subalgebra.inclusion hA).toRingHom) (by
      intro a ha
      obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton'.1 ha
      rw [map_mul]
      refine Ideal.mul_mem_left _ _ ?_
      obtain ⟨z, hz, hze⟩ := Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.PresentationSeminorm.exists_eq_mul_of_mem_spanIn_singleton hx
      have e1 : (Subalgebra.inclusion hA).toRingHom (∏ i, c.xA i ^ c.C.α i) = (⟨z, hz⟩ : R) * xa := Subtype.ext hze
      rw [RingHom.comp_apply, e1, map_mul, hθ]
      exact Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _ (Ideal.mul_mem_right _ _
        (Ideal.subset_span (Set.mem_insert _ _)))))
  refine ⟨σb.comp (Ideal.Quotient.mk _), fun a s hs => ?_, ?_⟩
  · rw [RingHom.comp_apply, hs, hσb]; rfl
  · rw [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _), map_zero]
end

set_option maxHeartbeats 1600000 in
theorem blowupBallContainsScaledBall_of_frobeniusLiftBase {Λ K : Type u} [CommRing Λ] [IsLocalRing Λ] [Field K] [Algebra Λ K] [FaithfulSMul Λ K]
    {p : ℕ} [Fact p.Prime] {κ : Type u} [Field κ] [CharP κ p] {red : Λ →+* κ} {e m : ℕ} {s : Fin e → Λ} {t : Fin m → Λ}
    {φ : Λ →+* Λ} (hB : FrobeniusLiftBase Λ p κ red s t φ) (hZ : ExistsZariskiChartAt Λ)
    {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] (Vp : PerfectCompleteValuation p O) {j0 : ℕ} (F : EquivariantBoundaryVariety Λ K j0)
    (hFp : F.p = p) (hsc : BoundaryContainsParameters F t) (hPt : ValuativePointProperties Λ) (hM : ModelProperties Λ) : BlowupBallContainsScaledBall Vp t F := by
  intro hAC hCy V V' I hMW hS hI hCo hO hS' P hP ρ hρ hconst r0 hr0pos hr0le Q hQ
  obtain ⟨n, π₀, r, h, ε₁, ψ₁, B, θ, R', R1, xa, c0, w0, hv, hψ₁, hrad1, hΦP, hΦQ, rPB, rQB, hR'V', hR'B, hcR',
    hR1V, hDom, hc0, hc0v, hw0, hθxa, hxaπ, hπsub⟩ :=
    exists_ballPresentation_of_inBall_mul Vp t F hPt hM hAC hCy V V' I hMW hS hI hCo hO P hP ρ hρ hconst r0 hr0pos hr0le Q hQ
  obtain ⟨q, hq, rfl⟩ := hR'B
  have hu := isUnit_of_not_mem_of_isCenter hv B θ P hΦP rPB q hcR'
  haveI := (Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltFieldIsValued Vp P.ξ P.dist).2.1
  haveI := (Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltFieldIsValued Vp Q.ξ Q.dist).2.1
  have hPξ' : Ideal.span {P.ξ} = Ideal.span {Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.ChartSchwarzLemma.constantCoeffAlgHom n (distinguishedPowerSeries π₀ (rescaleByTeichmuller r h))} := hΦP
  have hΦPm : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.ChartSchwarzLemma.constantCoeffAlgHom n (distinguishedPowerSeries π₀ (rescaleByTeichmuller r h)) ∈ Ideal.span {P.ξ} := by
    rw [hPξ']; exact Ideal.mem_span_singleton_self _
  have hΦQm : ψ₁ (distinguishedPowerSeries π₀ (rescaleByTeichmuller r h)) ∈ Ideal.span {Q.ξ} := by rw [hΦQ]; exact Ideal.mem_span_singleton_self _
  have rP' := readsThroughBallPoint_liftLocalization hCy B q hq θ hu hΦPm rPB
  have rQ' := readsThroughBallPoint_liftLocalization hCy B q hq θ hu hΦQm rQB
  obtain ⟨w, hwR, hwv⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.PointShadow.exists_localSeminorm_eq P
  have hcw : w.IsCentredAt (localizationAt B q) := (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.PointShadow.isCenteredAt_iff_isCenter ⟨hwR, hwv⟩ _).2 hcR'
  have hwπ : idealNorm F.X F.π w < 1 := by rw [← Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.PointShadow.untiltIdealNorm_eq_idealNorm ⟨hwR, hwv⟩]; exact hP.2
  have hlt := Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.PresentationSeminorm.lt_one_of_mem_pullback_of_idealNorm_lt_one F w hwπ hcw
  have h1R' : (1 : K) ∉ Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization.frameBoundaryIdeal F (localizationAt B q) := fun h1 => by
    have := hlt 1 h1; rw [w.one] at this; exact lt_irrefl _ this
  have hdom0 : ∃ R0 ∈ F.X, Dominates (localizationAt B q) R0 := by
    obtain ⟨W, hW, hVW⟩ := hMW
    obtain ⟨R0, hR0, hd0⟩ := Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.MonomialBoundedness.exists_dominates_mem_space_of_isBlowupModel hM hW (hVW.1 hR1V)
    exact ⟨R0, hR0, ⟨hd0.1.trans hDom.1, hd0.2.trans hDom.2⟩⟩
  obtain ⟨c', hR'c', -⟩ := hZ p κ red e m s t φ hB K j0 F (normalizedBlowup V I) V' (localizationAt B q) hFp hsc hO hR'V' hdom0 (hS' _ hR'V') h1R'
  have hA'R : c'.A ≤ localizationAt B q := Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.LocalizedUntiltPoint.le_of_mem_spec hR'c'
  set xα : K := ((∏ i, c'.xA i ^ c'.C.α i : c'.A) : K) with hxαdef
  have hxαR : xα ∈ localizationAt B q := hA'R (Subtype.prop _)
  have hπR' : Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization.frameBoundaryIdeal F (localizationAt B q) = spanIn (localizationAt B q) {xα} := c'.pi _ hR'c'
  have hxαπ : xα ∈ Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization.frameBoundaryIdeal F (localizationAt B q) := by rw [hπR']; exact Submodule.subset_span rfl
  obtain ⟨y, hy, hye⟩ := Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.PresentationSeminorm.exists_eq_mul_of_mem_spanIn_singleton (hπR' ▸ hxaπ)
  have hg0 : Ideal.Quotient.mk _ (algebraMap (WittVector p O) _ (WittVector.teichmuller p c0) * w0) = θ xa :=
    hθxa.symm
  have hc0pos : (0 : ℝ) < Vp.v c0 := by
    have : Vp.v c0 ≠ 0 := fun h0 => hc0 (Vp.eq_zero _ h0)
    exact_mod_cast pos_iff_ne_zero.2 this
  have hPxa : P.seminorm (xa : K) = Vp.v c0 := by
    rw [seminorm_eq_untiltNorm_of_span_eq (rPB xa) hPξ' hg0]
    have hN := Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation Vp _ (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.DistinguishedPowerSeriesLift.isDistinguished_distinguishedPowerSeries (h := rescaleByTeichmuller r h) hv (Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.ChartSchwarzLemma.constantCoeffAlgHom n))
    congr 1
    rw [map_mul, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply, hN.2.1, hN.1,
      hN.2.2.2.2.2.2.2.2.2.1 _ (hw0.map _), mul_one]
  obtain ⟨⟨-, hcQ, -⟩, -, -⟩ := inIntrinsicUnitBall_of_readsThroughBallPoint hCy hv B θ hψ₁ P Q hΦP hΦQ rPB rQB (localizationAt B q) ⟨q, hq, rfl⟩ hcR'
    (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization.frameBoundaryIdeal F) xa c0 hc0 hc0v w0 hw0 hθxa hxaπ hπsub
  have hv0 : P.seminorm 0 = 0 := by
    rw [← hwv]; exact (w.supp 0 (w.R.zero_mem)).2 (fun h0 => h0.2.1 rfl)
  have hPpos : 0 < P.seminorm xα := by
    have e := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.BallSeminorm.seminorm_mul P (hcR'.1 hy) (hcR'.1 hxαR)
    rw [← hye, hPxa] at e
    rcases (seminorm_nonneg P xα).lt_or_eq with h2 | h2
    · exact h2
    · rw [← h2, mul_zero] at e; linarith
  have hPlt : P.seminorm xα < 1 := by rw [← hwv]; exact hlt _ hxαπ
  have hxα0 : xα ≠ 0 := fun h0 => by rw [h0, hv0] at hPpos; exact lt_irrefl _ hPpos
  have hmα : xα ∈ boundaryMonoid (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization.frameBoundaryIdeal F) (localizationAt B q) := mem_boundaryMonoid_of_subset_spanIn hxαR hxα0 (by rw [hπR'])
  obtain ⟨gα, hgα⟩ := Ideal.Quotient.mk_surjective (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.DistinguishedPowerSeriesLift.liftLocalization B q hq θ hu ⟨xα, hxαR⟩)
  obtain ⟨gα', N, hrel⟩ := exists_mul_sub_teichmuller_pow_mem_span B q hq θ hu (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization.frameBoundaryIdeal F) xa c0 w0 hθxa hxaπ xα hmα gα hgα
  have hcN : c0 ^ N ≠ 0 := fun h0 => pow_ne_zero N (fun h1 => hc0 (Vp.eq_zero _ h1))
    (by rw [← map_pow, h0, Valuation.map_zero])
  obtain ⟨hmc, -⟩ := Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.divisorOfTeichmullerMulUnitNormConst Vp n π₀ (c0 ^ N) (rescaleByTeichmuller r h) gα gα' (w0 ^ N) hv hcN (hw0.pow N) hrel ε₁ ψ₁ hψ₁
  have hQα : Q.seminorm xα = P.seminorm xα := by
    rw [seminorm_eq_untiltNorm_of_span_eq (rQ' ⟨xα, hxαR⟩) hΦQ hgα, seminorm_eq_untiltNorm_of_span_eq (rP' ⟨xα, hxαR⟩) hPξ' hgα, hmc]; rfl
  have hQpos : 0 < Q.seminorm xα := hQα ▸ hPpos
  have hQlt : Q.seminorm xα < 1 := hQα ▸ hPlt
  obtain ⟨jP, τP, hChartLiftP, -, hspP⟩ := ChartLiftAtCenter.exists_isChartLift_coord_eq_teichmuller hAC c' (AlgHom.id Λ K) P
    (fun a ha => ⟨hcR'.1 (hA'R ha), (hcR'.2 a (hA'R ha)).1⟩) hPpos hPlt
  obtain ⟨jQ, τQ, hLQ, -, hspQ⟩ := ChartLiftAtCenter.exists_isChartLift_coord_eq_teichmuller hAC c' (AlgHom.id Λ K) Q
    (fun a ha => ⟨hcQ.1 (hA'R ha), (hcQ.2 a (hA'R ha)).1⟩) hQpos hQlt
  obtain ⟨J', hGG'⟩ := (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.existsUniqueFormalExpansionMap (p := p) (O := O) c'.n c'.S c'.C jP).1
  have eΦ0 : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.rescaleByPolyradius (fun _ => r) (distinguishedPowerSeries π₀ h) = distinguishedPowerSeries π₀ (rescaleByTeichmuller r h) := DistinguishedPowerSeriesRescaling.rescaleByTeichmuller_distinguishedPowerSeries r π₀ h
  have eΦ : Ideal.span {distinguishedPowerSeries π₀ (rescaleByTeichmuller r h)} = Ideal.span {Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.rescaleByPolyradius (fun _ => r) (distinguishedPowerSeries π₀ h)} := by rw [eΦ0]
  obtain ⟨σ0, hσ0, hσ0F⟩ := exists_chartRing_hom_extending_of_mem_spanIn c' hA'R (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.DistinguishedPowerSeriesLift.liftLocalization B q hq θ hu)
    (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.DistinguishedPowerSeriesLift.isDistinguished_distinguishedPowerSeries (Vp := Vp) (h := rescaleByTeichmuller r h) hv (Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.ChartSchwarzLemma.constantCoeffAlgHom n)) hc0 hc0v
    ⟨xa, Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltPointOfChartLift.le_localizationAt _ _ xa.2⟩ w0 ((Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.DistinguishedPowerSeriesLift.liftLocalization_apply B q hq θ hu xa).trans hθxa) (hπsub hxαπ)
  let σ := (Ideal.quotEquivOfEq eΦ).toRingHom.comp σ0
  have hσ : ∀ s g, Ideal.Quotient.mk _ g = σ s → Ideal.Quotient.mk _ g = σ0 s := by
    intro s g hg
    simp only [σ, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe] at hg
    rw [← (Ideal.quotEquivOfEq eΦ).symm_apply_apply (σ0 s), ← hg, Ideal.quotEquivOfEq_symm,
      Ideal.quotEquivOfEq_mk]
  have kP : ∀ s g, Ideal.Quotient.mk _ g = σ0 s → MvPowerSeries.constantCoeff g - jP s ∈ Ideal.span {P.ξ} :=
    sub_mem_span_untiltGenerator_of_readsThroughBallPoint hCy c' hChartLiftP hspP hPlt (Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.ChartSchwarzLemma.constantCoeffAlgHom n) hΦPm (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.DistinguishedPowerSeriesLift.liftLocalization B q hq θ hu)
      (fun a => (⟨a, hA'R a.2⟩ : localizationAt B q)) (fun a => rP' ⟨_, hA'R a.2⟩) σ0 hσ0 hσ0F
  have kQ : ∀ s g, Ideal.Quotient.mk _ g = σ0 s → ψ₁ g - jQ s ∈ Ideal.span {Q.ξ} :=
    sub_mem_span_untiltGenerator_of_readsThroughBallPoint hCy c' hLQ hspQ hQlt ψ₁ hΦQm (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.DistinguishedPowerSeriesLift.liftLocalization B q hq θ hu)
      (fun a => (⟨a, hA'R a.2⟩ : localizationAt B q)) (fun a => rQ' ⟨_, hA'R a.2⟩) σ0 hσ0 hσ0F
  have h4 : Ideal.span {jP (c'.C.definingEquation p)} = Ideal.span {MvPowerSeries.constantCoeff (distinguishedPowerSeries π₀ h)} := by
    rw [hspP, hΦP, ← DistinguishedPowerSeriesRescaling.rescaleByTeichmuller_distinguishedPowerSeries, Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.PowerSeriesQuotientEval.constantCoeff_rescaleByTeichmuller]
  have h5 : σ (c'.C.definingEquation p) = 0 := by
    simp only [σ, RingHom.comp_apply, hσ0F, map_zero]
  have h6 : ∀ s g, Ideal.Quotient.mk _ g = σ s →
      MvPowerSeries.constantCoeff g - jP s ∈ Ideal.span {MvPowerSeries.constantCoeff (distinguishedPowerSeries π₀ h)} := by
    intro s g hg; rw [← h4, hspP]; exact kP s g (hσ s g hg)
  have hxα0' : ((∏ i, c'.xA i ^ c'.C.α i : c'.A) : K) ≠ 0 := hxα0
  have h7 : ∀ i ∈ c'.C.xs, ∀ (ε : Fin n → O)
      (ψ : MvPowerSeries (Fin n) (WittVector p O) →ₐ[WittVector p O] WittVector p O)
      (g : MvPowerSeries (Fin n) (WittVector p O)), IsOpenUnitBallPoint Vp ε ψ → Ideal.Quotient.mk _ g = σ (c'.C.coord i) →
      untiltNorm Vp (ψ (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.rescaleByPolyradius (fun _ => r) (distinguishedPowerSeries π₀ h))) (ψ g - jP (c'.C.coord i)) ≤ Vp.v (τP i) := by
    intro i hi ε ψ g hψ hg
    rw [eΦ0]
    have hg0 := hσ _ g hg
    have hxiR : ((c'.xA i : c'.A) : K) ∈ localizationAt B q := hA'R (Subtype.prop _)
    obtain ⟨y', hy', hxy⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.LiftValuation.exists_monomial_eq_logCoordinate_mul c' hi
    have hsub : Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization.frameBoundaryIdeal F (localizationAt B q) ⊆ spanIn (localizationAt B q) {((c'.xA i : c'.A) : K)} := by
      rw [hπR']; intro f hf; rw [hxαdef, hxy] at hf; exact Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.PresentationSeminorm.spanIn_singleton_mul_subset (hA'R hy') hf
    have hxi0 : ((c'.xA i : c'.A) : K) ≠ 0 := fun h0 => by
      rw [hxy, h0, zero_mul] at hxα0'; exact hxα0' rfl
    have hmi : ((c'.xA i : c'.A) : K) ∈ boundaryMonoid (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization.frameBoundaryIdeal F) (localizationAt B q) := mem_boundaryMonoid_of_subset_spanIn hxiR hxi0 hsub
    obtain ⟨gi', Ni, hreli⟩ := exists_mul_sub_teichmuller_pow_mem_span B q hq θ hu (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization.frameBoundaryIdeal F) xa c0 w0 hθxa hxaπ _ hmi g
      (hg0.trans (hσ0 _ _ (c'.hx i).symm))
    obtain ⟨wi, hwi, hwie⟩ := hChartLiftP.2.1.1 i hi
    have hcc := kP _ g hg0
    rw [hΦP] at hcc
    exact untiltNorm_sub_teichmuller_mul_le hv hc0 hw0 Ni hreli (jP (c'.C.coord i)) (τP i) wi hwi hwie hcc ε ψ hψ
  obtain ⟨Θ, hΘ0, hΘ⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.DistinguishedQuotientHausdorff.chartMapFactorsThroughSubst Vp n c'.n c'.S c'.C jP τP J' π₀ (fun _ => r) h σ hv hChartLiftP.2.1 hGG' h4
    h5 h6 h7
  have ha : MvPowerSeries.HasSubst Θ := MvPowerSeries.hasSubst_of_constantCoeff_zero hΘ0
  have kΘ : ∀ s, jQ s - ψ₁ (MvPowerSeries.subst Θ (J' s)) ∈ Ideal.span {Q.ξ} := by
    intro s
    have := kQ s _ (hσ s _ (hΘ s))
    rw [← neg_sub]; exact (Ideal.neg_mem_iff _).2 this
  have hccG : ∀ s, MvPowerSeries.constantCoeff (MvPowerSeries.subst Θ (J' s)) = jP s := fun s => by
    rw [CoordinateDisplacement.constantCoeff_subst_of_constantCoeff_eq_zero hΘ0, hGG'.1]
  have hdQ : IsDistinguished Vp (jQ (c'.C.definingEquation p)) := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GaussNormBallPoints.liftEquationIsDistinguished Vp c'.n c'.S c'.C jQ τQ hLQ.2.1
  have hIsNear : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsNear Vp c'.C jP jQ := by
    obtain ⟨ϖ, hϖ, hb⟩ := exists_sub_constantCoeff_mem_span_teichmuller hψ₁
    refine Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltNormEstimates.isNear_of_sub_mem_span ϖ hϖ fun s => ?_
    have e : jQ s - jP s = (jQ s - ψ₁ (MvPowerSeries.subst Θ (J' s))) +
        (ψ₁ (MvPowerSeries.subst Θ (J' s)) - MvPowerSeries.constantCoeff (MvPowerSeries.subst Θ (J' s))) := by
      rw [hccG]; ring
    rw [e]
    exact add_mem (Ideal.span_mono (by simp) (hspQ ▸ kΘ s)) (hb _ hdQ _)
  have NQ := Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation Vp _ hdQ
  have hdV : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.chartDistance Vp c'.C jP jQ ≤ Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ballRadius Vp ε₁ := by
    unfold Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.chartDistance
    refine Finset.sup_le fun i _ => ?_
    have eG : ψ₁ (MvPowerSeries.subst Θ (J' (c'.C.coord i))) - jP (c'.C.coord i) = jP (c'.C.logFactor i) * ψ₁ (Θ i) := by
      rw [hGG'.2 i, ← MvPowerSeries.coe_substAlgHom ha, map_add, map_mul, AlgHom.commutes, AlgHom.commutes,
        MvPowerSeries.coe_substAlgHom, MvPowerSeries.subst_X ha, map_add, map_mul, AlgHom.commutes,
        AlgHom.commutes, Algebra.algebraMap_self]
      simp only [RingHom.id_apply]
      ring
    have hnum : untiltNorm Vp (jQ (c'.C.definingEquation p)) (jQ (c'.C.coord i) - jP (c'.C.coord i)) =
        untiltNorm Vp (jQ (c'.C.definingEquation p)) (jP (c'.C.logFactor i) * ψ₁ (Θ i)) := by
      rw [← eG]; apply NQ.2.2.2.2.2.2.1
      have e2 : jQ (c'.C.coord i) - jP (c'.C.coord i) - (ψ₁ (MvPowerSeries.subst Θ (J' (c'.C.coord i))) - jP (c'.C.coord i)) =
          jQ (c'.C.coord i) - ψ₁ (MvPowerSeries.subst Θ (J' (c'.C.coord i))) := by ring
      rw [e2, hspQ]; exact kΘ _
    rw [hnum, NQ.2.1]
    have hle := Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.normLeRadiusOfConstantCoeffZero Vp n (Θ i) ε₁ ψ₁ _ (hΘ0 i) hψ₁ hdQ
    by_cases h0 : untiltNorm Vp (jQ (c'.C.definingEquation p)) (jP (c'.C.logFactor i)) = 0
    · rw [h0, zero_mul, zero_div]; positivity
    · rw [mul_div_cancel_left₀ _ h0]; exact hle
  exact ⟨c', jP, jQ, τP, τQ, hChartLiftP, hLQ, hIsNear, by simp only [if_true]; exact lt_of_le_of_lt hdV hrad1⟩

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.TeichmullerApproximation

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls
universe u
theorem ballPropertyOfOrderPremises_of_existsZariskiChartAt {Λ : Type u} [CommRing Λ] [IsLocalRing Λ] {p : ℕ} [Fact p.Prime] {κ : Type u} [Field κ]
    [CharP κ p] {red : Λ →+* κ} {e m : ℕ} {s : Fin e → Λ} {t : Fin m → Λ} {φ : Λ →+* Λ} (hZ : ExistsZariskiChartAt Λ) :
    BallPropertyOfOrderPremises Λ p κ red s t φ := by
  intro K _ _ _ j F O _ _ _ Vp h
  exact TeichmullerApproximation.blowupBallContainsScaledBall_of_frobeniusLiftBase h.1 hZ Vp F h.2.1 h.2.2.1 (FrobeniusLiftBase.valuativePointProperties_of_frobeniusLiftBase h.1)
    (FrobeniusLiftBase.modelProperties_of_frobeniusLiftBase (FiniteNormalization.normalizationFinite_of_finiteNormalization Λ (ConsOneMulXNormalization.finiteNormalization_of_frobeniusLiftBase p κ Λ red e m s t φ h.1)) h.1)
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls
