import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.DistinguishedQuotient
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.ChartNearness
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.TorusFrames.SeminormEqUntiltNorm
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.TorusFrames.LogChartOfLocalization
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.ChartLocalization
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.SchwarzLinearDecomposition
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.EvaluationAtCenter
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltPointOfChartLift
universe u

section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {Vp : PerfectCompleteValuation p O} {n : ℕ}

theorem exists_constantCoeff_sub_mem_span_of_isBallPt {ε : Fin n → O}
    {ψ : MvPowerSeries (Fin n) (WittVector p O) →ₐ[WittVector p O] WittVector p O} (hψ : IsOpenUnitBallPoint Vp ε ψ) :
    ∃ ϖ : O, Vp.v ϖ < 1 ∧ ∀ g : MvPowerSeries (Fin n) (WittVector p O),
      WittVector.constantCoeff (ψ g) - WittVector.constantCoeff (MvPowerSeries.constantCoeff g) ∈
        Ideal.span {ϖ} := by
  obtain ⟨ϖ, hϖ, hdiv⟩ : ∃ ϖ : O, Vp.v ϖ < 1 ∧ ∀ i, ε i ∈ Ideal.span {ϖ} := by
    rcases isEmpty_or_nonempty (Fin n) with hn | hn
    · exact ⟨0, by rw [map_zero]; exact zero_lt_one, fun i => (IsEmpty.false i).elim⟩
    · obtain ⟨i0, -, hi0⟩ := Finset.exists_max_image Finset.univ (fun i => Vp.v (ε i)) Finset.univ_nonempty
      exact ⟨ε i0, hψ.1 i0, fun i => Ideal.mem_span_singleton.2 (Vp.dvd_of_le _ _ (hi0 i (Finset.mem_univ i)))⟩
  refine ⟨ϖ, hϖ, fun g => ?_⟩
  set g' := g - algebraMap (WittVector p O) (MvPowerSeries (Fin n) (WittVector p O))
    (MvPowerSeries.constantCoeff g) with hg'
  have hg0 : MvPowerSeries.constantCoeff g' = 0 := by
    rw [hg', map_sub, SchwarzLemmaLinearPart.constantCoeff_algebraMap, sub_self]
  obtain ⟨G, hG⟩ := SchwarzLemmaLinearPart.exists_eq_sum_X_mul_of_constantCoeff_eq_zero g' hg0
  have e : ψ g - MvPowerSeries.constantCoeff g = ψ g' := by
    rw [hg', map_sub, AlgHom.commutes]; rfl
  rw [← map_sub, e, hG.1, map_sum, map_sum]
  refine Ideal.sum_mem _ fun i _ => ?_
  rw [map_mul, hψ.2 i, map_mul, WittVector.constantCoeff_apply, WittVector.teichmuller_coeff_zero]
  exact Ideal.mul_mem_right _ _ (hdiv i)

theorem constantCoeff_phi_mem_span {π₀ : O} {h : MvPowerSeries (Fin n) (WittVector p O)}
    (ψ' : MvPowerSeries (Fin n) (WittVector p O) →ₐ[WittVector p O] WittVector p O) :
    WittVector.constantCoeff (ψ' (distinguishedPowerSeries π₀ h)) ∈ Ideal.span {π₀} := by
  rw [distinguishedPowerSeries, map_sub, map_mul, AlgHom.commutes, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply,
    RingHom.id_apply, map_sub, map_mul, map_natCast, CharP.cast_eq_zero, zero_sub,
    WittVector.constantCoeff_apply, WittVector.teichmuller_coeff_zero]
  exact (Ideal.neg_mem_iff _).2 (Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _))

theorem constantCoeff_sub_mem_span_of_quotient_eq {ξ Φ' : WittVector p O} {π₀ : O} (hξ : Ideal.span {ξ} = Ideal.span {Φ'})
    (hΦ' : WittVector.constantCoeff Φ' ∈ Ideal.span {π₀}) {w w' : WittVector p O}
    (h : Ideal.Quotient.mk (Ideal.span {ξ}) w = Ideal.Quotient.mk _ w') :
    WittVector.constantCoeff w - WittVector.constantCoeff w' ∈ Ideal.span {π₀} := by
  rw [Ideal.Quotient.eq, hξ] at h
  obtain ⟨d, hd⟩ := Ideal.mem_span_singleton'.1 h
  rw [← map_sub, ← hd, map_mul]
  exact Ideal.mul_mem_left _ _ hΦ'

end

section
variable {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K]
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {Vp : PerfectCompleteValuation p O} {m : ℕ} {t : Fin m → Λ} {n : ℕ}

theorem seminorm_eq_untiltNorm_of_span_eq {T : Type u} [CommRing T] {Φ : MvPowerSeries (Fin n) (WittVector p O)}
    {θ : T →+* MvPowerSeries (Fin n) (WittVector p O) ⧸ Ideal.span {Φ}}
    {ψ : MvPowerSeries (Fin n) (WittVector p O) →ₐ[WittVector p O] WittVector p O} {X : UntiltPoint Vp Λ K t} {x : K}
    {tt : T} (hr : ReadsThroughBallPoint θ ψ X x tt) (hξ : Ideal.span {X.ξ} = Ideal.span {ψ Φ})
    {g : MvPowerSeries (Fin n) (WittVector p O)} (hg : Ideal.Quotient.mk _ g = θ tt) :
    X.seminorm x = (untiltNorm Vp (ψ Φ) (ψ g) : ℝ) := by
  rw [seminorm_eq_untiltNorm_untiltGenerator (Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltFieldIsValued Vp) hr hg, Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.ChartSchwarzLemma.untiltNorm_congr_of_span_eq Vp hξ]

theorem untiltFieldNorm_eval_sub_eq_untiltNorm {T : Type u} [CommRing T] {Φ : MvPowerSeries (Fin n) (WittVector p O)}
    {θ : T →+* MvPowerSeries (Fin n) (WittVector p O) ⧸ Ideal.span {Φ}}
    {ψ : MvPowerSeries (Fin n) (WittVector p O) →ₐ[WittVector p O] WittVector p O} {X : UntiltPoint Vp Λ K t} {x : K}
    {tt : T} (hr : ReadsThroughBallPoint θ ψ X x tt) (hξ : Ideal.span {X.ξ} = Ideal.span {ψ Φ})
    {g : MvPowerSeries (Fin n) (WittVector p O)} (hg : Ideal.Quotient.mk _ g = θ tt) (hx : x ∈ X.R)
    (a : WittVector p O) :
    untiltFieldNorm Vp X.ξ (X.η ⟨x, hx⟩ - algebraMap (UntiltRing Vp X.ξ) (UntiltField Vp X.ξ) (Ideal.Quotient.mk _ a)) =
      untiltNorm Vp (ψ Φ) (ψ g - a) := by
  obtain ⟨h1, -, -, -, -, h6, -⟩ := Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltFieldIsValued Vp X.ξ X.dist
  rw [← hr.2 g hg, ← map_sub, ← map_sub, h6, h1, Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.ChartSchwarzLemma.untiltNorm_congr_of_span_eq Vp hξ]

theorem readsThroughBallPoint_liftLocalization (hCy : UntiltFieldIsValued Vp) {Φ : MvPowerSeries (Fin n) (WittVector p O)} (B : Subalgebra Λ K)
    (q : Ideal B) (hq : q.IsPrime) (θ : B →+* MvPowerSeries (Fin n) (WittVector p O) ⧸ Ideal.span {Φ})
    (hu : ∀ s : B, s ∉ q → IsUnit (θ s))
    {ψ : MvPowerSeries (Fin n) (WittVector p O) →ₐ[WittVector p O] WittVector p O} {X : UntiltPoint Vp Λ K t}
    (hΦ : ψ Φ ∈ Ideal.span {X.ξ}) (hR : ∀ b : B, ReadsThroughBallPoint θ ψ X (b : K) b)
    (x : localizationAt B q) : ReadsThroughBallPoint (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.DistinguishedPowerSeriesLift.liftLocalization B q hq θ hu) ψ X (x : K) x := by
  obtain ⟨a, s, hs, e⟩ := exists_mul_eq_of_mem_localizationAt B q hq x x.2
  have rs : ReadsThroughBallPoint (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.DistinguishedPowerSeriesLift.liftLocalization B q hq θ hu) ψ X (s : K) ⟨s, Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltPointOfChartLift.le_localizationAt _ _ s.2⟩ :=
    readsThroughBallPoint_congr (hR s) (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.DistinguishedPowerSeriesLift.liftLocalization_apply B q hq θ hu s)
  have hne := eval_ne_zero_of_isUnit hCy hΦ rs (by rw [Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.DistinguishedPowerSeriesLift.liftLocalization_apply]; exact hu s hs)
  have rxs : ReadsThroughBallPoint (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.DistinguishedPowerSeriesLift.liftLocalization B q hq θ hu) ψ X ((x : K) * (s : K)) (x * ⟨s, Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltPointOfChartLift.le_localizationAt _ _ s.2⟩) := by
    rw [e]
    refine readsThroughBallPoint_congr (hR a) ?_
    rw [← Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.DistinguishedPowerSeriesLift.liftLocalization_apply B q hq θ hu a]
    congr 1
    exact Subtype.ext e
  exact readsThroughBallPoint_of_mul hCy rs hne rxs (coe_ne_zero_of_notMem hs)

end

section
variable {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K]
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {Vp : PerfectCompleteValuation p O} {m : ℕ} {t : Fin m → Λ} {n : ℕ}

theorem inIntrinsicUnitBall_of_readsThroughBallPoint (hCy : UntiltFieldIsValued Vp) {π₀ : O} {h : MvPowerSeries (Fin n) (WittVector p O)} (hv : Vp.v π₀ < 1)
    (B : Subalgebra Λ K) (θ : B →+* MvPowerSeries (Fin n) (WittVector p O) ⧸ Ideal.span {distinguishedPowerSeries π₀ h})
    {ε : Fin n → O} {ψ : MvPowerSeries (Fin n) (WittVector p O) →ₐ[WittVector p O] WittVector p O}
    (hψ : IsOpenUnitBallPoint Vp ε ψ) (P Q : UntiltPoint Vp Λ K t)
    (hPξ : Ideal.span {P.ξ} = Ideal.span {MvPowerSeries.constantCoeff (distinguishedPowerSeries π₀ h)})
    (hQξ : Ideal.span {Q.ξ} = Ideal.span {ψ (distinguishedPowerSeries π₀ h)})
    (hRP : ∀ b : B, ReadsThroughBallPoint θ (Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.ChartSchwarzLemma.constantCoeffAlgHom n) P (b : K) b) (hRQ : ∀ b : B, ReadsThroughBallPoint θ ψ Q (b : K) b)
    (R' : Subalgebra Λ K) (hR' : R' ∈ spec B) (hcP : IsCenter P R')
    (π : IdealSheaf Λ K) (xa : B) (c0 : O) (hc0 : c0 ≠ 0) (hc0v : Vp.v c0 < 1)
    (w0 : MvPowerSeries (Fin n) (WittVector p O)) (hw0 : IsUnit w0)
    (hθxa : θ xa = Ideal.Quotient.mk _ (algebraMap _ _ (WittVector.teichmuller p c0) * w0))
    (hxaπ : (xa : K) ∈ π R') (hπR' : π R' ⊆ spanIn R' {(xa : K)}) :
    InIntrinsicUnitBall π R' P Q := by
  obtain ⟨q, hq, rfl⟩ := hR'
  have hPξ' : Ideal.span {P.ξ} = Ideal.span {Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.ChartSchwarzLemma.constantCoeffAlgHom n (distinguishedPowerSeries π₀ h)} := hPξ
  have : IsDomain (UntiltRing Vp P.ξ) := (hCy P.ξ P.dist).2.1
  have : IsDomain (UntiltRing Vp Q.ξ) := (hCy Q.ξ Q.dist).2.1
  have hΦP : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.ChartSchwarzLemma.constantCoeffAlgHom n (distinguishedPowerSeries π₀ h) ∈ Ideal.span {P.ξ} := by
    rw [hPξ']; exact Ideal.mem_span_singleton_self _
  have hΦQ : ψ (distinguishedPowerSeries π₀ h) ∈ Ideal.span {Q.ξ} := by rw [hQξ]; exact Ideal.mem_span_singleton_self _
  have hd0 := Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.DistinguishedPowerSeriesLift.isDistinguished_distinguishedPowerSeries (Vp := Vp) (h := h) hv (Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.ChartSchwarzLemma.constantCoeffAlgHom n)
  have hdQ := Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.DistinguishedPowerSeriesLift.isDistinguished_distinguishedPowerSeries (Vp := Vp) (h := h) hv ψ
  have hunit : ∀ s : B, s ∉ q → IsUnit (θ s) := by
    intro s hs
    have hU := Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.ChartLocalization.isUnitIn_localizationAt B q hs
    have hsR : (s : K) ∈ localizationAt B q := Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltPointOfChartLift.le_localizationAt _ _ s.2
    have hv1 : P.seminorm (s : K) = 1 :=
      le_antisymm (hcP.2 _ hsR).1 (not_lt.1 fun hlt => ((hcP.2 _ hsR).2.1 hlt) hU)
    obtain ⟨g, hg⟩ := Ideal.Quotient.mk_surjective (θ s)
    rw [seminorm_eq_untiltNorm_of_span_eq (hRP s) hPξ' hg, Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.ChartSchwarzLemma.constantCoeffAlgHom_apply, Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.ChartSchwarzLemma.constantCoeffAlgHom_apply] at hv1
    have h1 : untiltNorm Vp (MvPowerSeries.constantCoeff (distinguishedPowerSeries π₀ h)) (MvPowerSeries.constantCoeff g) = 1 := by
      exact_mod_cast hv1
    obtain ⟨w, k, hw, he⟩ := Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.powerSeriesQuotientDistinguishedIsLocal Vp n π₀ h g hv h1
    rw [← hg, he, map_add, map_mul, Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _),
      zero_mul, add_zero]
    exact hw.map _
  have hRP' := readsThroughBallPoint_liftLocalization hCy B q hq θ hunit hΦP hRP
  have hRQ' := readsThroughBallPoint_liftLocalization hCy B q hq θ hunit hΦQ hRQ
  have hle : localizationAt B q ≤ Q.R := fun f hf => (hRQ' ⟨f, hf⟩).1
  have hcQ : IsCenter Q (localizationAt B q) := by
    refine ⟨hle, fun f hf => ?_⟩
    obtain ⟨g, hg⟩ := Ideal.Quotient.mk_surjective (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.DistinguishedPowerSeriesLift.liftLocalization B q hq θ hunit ⟨f, hf⟩)
    have eQ := seminorm_eq_untiltNorm_of_span_eq (hRQ' ⟨f, hf⟩) hQξ hg
    have eP := seminorm_eq_untiltNorm_of_span_eq (hRP' ⟨f, hf⟩) hPξ' hg
    refine ⟨?_, ?_⟩
    · rw [eQ]; exact_mod_cast (Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation Vp _ hdQ).2.2.2.2.2.1 _
    · rw [← (hcP.2 f hf).2, eQ, eP]
      have h3 := Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.DistinguishedPowerSeriesLift.v_constantCoeff_sub_lt_one hψ g
      rw [map_sub] at h3
      have e1 : ((untiltNorm Vp (ψ (distinguishedPowerSeries π₀ h)) (ψ g) : ℝ) < 1) ↔ untiltNorm Vp (ψ (distinguishedPowerSeries π₀ h)) (ψ g) < 1 := by norm_cast
      have e2 : ((untiltNorm Vp (Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.ChartSchwarzLemma.constantCoeffAlgHom n (distinguishedPowerSeries π₀ h)) (Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.ChartSchwarzLemma.constantCoeffAlgHom n g) : ℝ) < 1) ↔
          untiltNorm Vp (Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.ChartSchwarzLemma.constantCoeffAlgHom n (distinguishedPowerSeries π₀ h)) (Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.ChartSchwarzLemma.constantCoeffAlgHom n g) < 1 := by norm_cast
      rw [e1, e2, Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.UntiltNormLtOneIdeal.untiltNorm_lt_one_iff hdQ, Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.UntiltNormLtOneIdeal.untiltNorm_lt_one_iff hd0]
      exact Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.DistinguishedPowerSeriesLift.v_lt_one_iff_of_v_sub_lt_one h3
  have hres : ∀ f (hPf : f ∈ P.R) (hQf : f ∈ Q.R), f ∈ localizationAt B q → ∀ a : WittVector p O,
      algebraMap (UntiltRing Vp P.ξ) (UntiltField Vp P.ξ) (Ideal.Quotient.mk _ a) = P.η ⟨f, hPf⟩ →
      untiltFieldNorm Vp Q.ξ (Q.η ⟨f, hQf⟩ - algebraMap (UntiltRing Vp Q.ξ) (UntiltField Vp Q.ξ) (Ideal.Quotient.mk _ a)) < 1 := by
    intro f hPf hQf hf a ha
    obtain ⟨g, hg⟩ := Ideal.Quotient.mk_surjective (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.DistinguishedPowerSeriesLift.liftLocalization B q hq θ hunit ⟨f, hf⟩)
    rw [untiltFieldNorm_eval_sub_eq_untiltNorm (hRQ' ⟨f, hf⟩) hQξ hg hQf a]
    have hP := (hRP' ⟨f, hf⟩).2 g hg
    have e1 : Ideal.Quotient.mk (Ideal.span {P.ξ}) (Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.ChartSchwarzLemma.constantCoeffAlgHom n g) = Ideal.Quotient.mk _ a :=
      IsFractionRing.injective _ (UntiltField Vp P.ξ) (hP.trans ha.symm)
    rw [Ideal.Quotient.eq] at e1
    have h2 := Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.UntiltNormLtOneIdeal.v_constantCoeff_lt_one_of_mem_span P.dist e1
    have h3 := Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.DistinguishedPowerSeriesLift.v_constantCoeff_sub_lt_one hψ g
    rw [Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.UntiltNormLtOneIdeal.untiltNorm_lt_one_iff hdQ]
    have e : ψ g - a = (ψ g - MvPowerSeries.constantCoeff g) + (Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.ChartSchwarzLemma.constantCoeffAlgHom n g - a) := by
      rw [Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.ChartSchwarzLemma.constantCoeffAlgHom_apply]; ring
    rw [e, ← Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.UntiltNormLtOneIdeal.constantCoeff_eq_coeff_zero, map_add]; exact Valuation.map_add_lt _ h3 h2
  obtain ⟨ϖε, hϖε, hball⟩ := exists_constantCoeff_sub_mem_span_of_isBallPt hψ
  set ϖ := MaxByValuation.maxByValuation Vp (MaxByValuation.maxByValuation Vp ϖε π₀) c0 with hϖdef
  have hϖ : Vp.v ϖ < 1 := MaxByValuation.maxByValuation_lt_one Vp (MaxByValuation.maxByValuation_lt_one Vp hϖε hv) hc0v
  have hε : Vp.v ϖε ≤ Vp.v ϖ := (MaxByValuation.le_maxByValuation_left Vp _ _).trans (MaxByValuation.le_maxByValuation_left Vp _ _)
  have hπ0 : Vp.v π₀ ≤ Vp.v ϖ := (MaxByValuation.le_maxByValuation_right Vp _ _).trans (MaxByValuation.le_maxByValuation_left Vp _ _)
  have hc0le : Vp.v c0 ≤ Vp.v ϖ := MaxByValuation.le_maxByValuation_right Vp _ _
  have hxaR : (xa : K) ∈ localizationAt B q := Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltPointOfChartLift.le_localizationAt _ _ xa.2
  have hθ'xa : Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.DistinguishedPowerSeriesLift.liftLocalization B q hq θ hunit ⟨xa, hxaR⟩ =
      Ideal.Quotient.mk _ (algebraMap _ _ (WittVector.teichmuller p c0) * w0) := by
    rw [Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.DistinguishedPowerSeriesLift.liftLocalization_apply, hθxa]
  have hxa : ∀ (X : UntiltPoint Vp Λ K t) (hcX : IsCenter X (localizationAt B q))
      (ψX : MvPowerSeries (Fin n) (WittVector p O) →ₐ[WittVector p O] WittVector p O),
      ReadsThroughBallPoint (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.DistinguishedPowerSeriesLift.liftLocalization B q hq θ hunit) ψX X (xa : K) ⟨xa, hxaR⟩ →
      Ideal.span {X.ξ} = Ideal.span {ψX (distinguishedPowerSeries π₀ h)} →
      untiltRingNorm Vp X.ξ (evalAtCenterRingHom hCy X hcX ⟨xa, hxaR⟩) = Vp.v c0 := by
    intro X hcX ψX hr hXξ
    have h1 := (hCy _ X.dist).2.2.2.2.2.1 (evalAtCenterRingHom hCy X hcX ⟨xa, hxaR⟩)
    rw [algebraMap_eq_eval_of_mem_support hCy X hcX ⟨xa, hxaR⟩ (hcX.1 hxaR)] at h1
    have h2 := seminorm_eq_untiltFieldNorm_eval X ⟨xa, hcX.1 hxaR⟩
    rw [h1] at h2
    have h3 := seminorm_eq_untiltNorm_of_span_eq hr hXξ hθ'xa.symm
    have e3 : ψX (algebraMap _ _ (WittVector.teichmuller p c0) * w0) = WittVector.teichmuller p c0 * ψX w0 := by
      rw [map_mul, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply]
    have hN := Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation Vp _ (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.DistinguishedPowerSeriesLift.isDistinguished_distinguishedPowerSeries (Vp := Vp) (h := h) hv ψX)
    rw [e3, hN.2.1, hN.1, hN.2.2.2.2.2.2.2.2.2.1 _ (hw0.map ψX), mul_one] at h3
    have : (untiltRingNorm Vp X.ξ (evalAtCenterRingHom hCy X hcX ⟨xa, hxaR⟩) : ℝ) = Vp.v c0 := by rw [← h2]; exact h3
    exact_mod_cast this
  have hbound : ∀ (X : UntiltPoint Vp Λ K t) (hcX : IsCenter X (localizationAt B q)),
      untiltRingNorm Vp X.ξ (evalAtCenterRingHom hCy X hcX ⟨xa, hxaR⟩) = Vp.v c0 →
      ∀ x ∈ Ideal.span {x : localizationAt B q | (x : K) ∈ π (localizationAt B q)},
        untiltRingNorm Vp X.ξ (evalAtCenterRingHom hCy X hcX x) ≤ Vp.v ϖ := by
    intro X hcX hXxa x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨r, hr, hre⟩ := Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.PresentationSeminorm.exists_eq_mul_of_mem_spanIn_singleton (hπR' hx)
      have e : x = ⟨r, hr⟩ * ⟨xa, hxaR⟩ := Subtype.ext hre
      rw [e, map_mul, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.UnitBallSubalgebra.untiltRingNorm_mul hCy X.dist, hXxa]
      calc untiltRingNorm Vp X.ξ (evalAtCenterRingHom hCy X hcX ⟨r, hr⟩) * Vp.v c0 ≤ 1 * Vp.v ϖ :=
            mul_le_mul' (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.UnitBallSubalgebra.untiltRingNorm_le_one hCy X.dist _) hc0le
        _ = Vp.v ϖ := one_mul _
    | zero => rw [map_zero, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.UnitBallSubalgebra.untiltRingNorm_zero hCy X.dist]; positivity
    | add x y _ _ hx hy =>
      rw [map_add]; exact (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.UnitBallSubalgebra.untiltRingNorm_add_le_max hCy X.dist _ _).trans (max_le hx hy)
    | smul a x _ hx =>
      rw [smul_eq_mul, map_mul, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.UnitBallSubalgebra.untiltRingNorm_mul hCy X.dist]
      calc untiltRingNorm Vp X.ξ (evalAtCenterRingHom hCy X hcX a) * untiltRingNorm Vp X.ξ (evalAtCenterRingHom hCy X hcX x) ≤ 1 * Vp.v ϖ :=
            mul_le_mul' (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.UnitBallSubalgebra.untiltRingNorm_le_one hCy X.dist _) hx
        _ = Vp.v ϖ := one_mul _
  have hcong : ∀ (a : localizationAt B q) (wP wQ : WittVector p O), Ideal.Quotient.mk _ wP = evalAtCenterRingHom hCy P hcP a →
      Ideal.Quotient.mk _ wQ = evalAtCenterRingHom hCy Q hcQ a →
      WittVector.constantCoeff wP - WittVector.constantCoeff wQ ∈ Ideal.span {ϖ} := by
    intro a wP wQ hwP hwQ
    obtain ⟨g, hg⟩ := Ideal.Quotient.mk_surjective (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.DistinguishedPowerSeriesLift.liftLocalization B q hq θ hunit a)
    have hPa := (hRP' a).2 g hg
    have hQa := (hRQ' a).2 g hg
    have eP : Ideal.Quotient.mk (Ideal.span {P.ξ}) wP = Ideal.Quotient.mk _ (Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.ChartSchwarzLemma.constantCoeffAlgHom n g) := by
      rw [hwP]; apply algebraMap_untiltRing_untiltField_injective hCy P; rw [algebraMap_eq_eval_of_mem_support hCy P hcP a (hRP' a).1, ← hPa]
    have eQ : Ideal.Quotient.mk (Ideal.span {Q.ξ}) wQ = Ideal.Quotient.mk _ (ψ g) := by
      rw [hwQ]; apply algebraMap_untiltRing_untiltField_injective hCy Q; rw [algebraMap_eq_eval_of_mem_support hCy Q hcQ a (hRQ' a).1, ← hQa]
    have A1 := constantCoeff_sub_mem_span_of_quotient_eq hPξ' (constantCoeff_phi_mem_span (Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.ChartSchwarzLemma.constantCoeffAlgHom n)) eP
    have A2 := constantCoeff_sub_mem_span_of_quotient_eq hQξ (constantCoeff_phi_mem_span ψ) eQ
    have A3 := hball g
    have e : WittVector.constantCoeff wP - WittVector.constantCoeff wQ =
        (WittVector.constantCoeff wP - WittVector.constantCoeff (Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.ChartSchwarzLemma.constantCoeffAlgHom n g)) -
        (WittVector.constantCoeff wQ - WittVector.constantCoeff (ψ g)) -
        (WittVector.constantCoeff (ψ g) - WittVector.constantCoeff (MvPowerSeries.constantCoeff g)) := by
      rw [Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.ChartSchwarzLemma.constantCoeffAlgHom_apply]; ring
    rw [e]
    exact Ideal.sub_mem _ (Ideal.sub_mem _ (MaxByValuation.mem_span_singleton_of_valuation_le Vp A1 hπ0) (MaxByValuation.mem_span_singleton_of_valuation_le Vp A2 hπ0))
      (MaxByValuation.mem_span_singleton_of_valuation_le Vp A3 hε)
  have hnear : NearAt π (localizationAt B q) P Q :=
    ⟨evalAtCenterRingHom hCy P hcP, evalAtCenterRingHom hCy Q hcQ, fun x hx => algebraMap_eq_eval_of_mem_support hCy P hcP x hx, fun x hx => algebraMap_eq_eval_of_mem_support hCy Q hcQ x hx,
      ϖ, hϖ, hbound P hcP (hxa P hcP _ (hRP' ⟨xa, hxaR⟩) hPξ'), hbound Q hcQ (hxa Q hcQ ψ (hRQ' ⟨xa, hxaR⟩) hQξ),
      hcong⟩
  refine ⟨⟨hcP, hcQ, hres⟩, hnear, ?_⟩
  intro mm hm hPm hQm
  obtain ⟨hmR, -, hrad⟩ := hm
  obtain ⟨-, N, hN⟩ := hrad hxaπ
  obtain ⟨m', hm'R, hm'e⟩ := Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.PresentationSeminorm.exists_eq_mul_of_mem_spanIn_singleton hN
  obtain ⟨gm, hgm⟩ := Ideal.Quotient.mk_surjective (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.DistinguishedPowerSeriesLift.liftLocalization B q hq θ hunit ⟨mm, hmR⟩)
  obtain ⟨gm', hgm'⟩ := Ideal.Quotient.mk_surjective (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.DistinguishedPowerSeriesLift.liftLocalization B q hq θ hunit ⟨m', hm'R⟩)
  have hrel : gm * gm' - algebraMap _ _ (WittVector.teichmuller p (c0 ^ N)) * w0 ^ N ∈
      Ideal.span {distinguishedPowerSeries π₀ h} := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, sub_eq_zero, map_mul, hgm, hgm', ← map_mul]
    have e : (⟨mm, hmR⟩ : localizationAt B q) * ⟨m', hm'R⟩ = ⟨xa, Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltPointOfChartLift.le_localizationAt _ _ xa.2⟩ ^ N := by
      apply Subtype.ext
      push_cast
      rw [hm'e, mul_comm]
    rw [e, map_pow, Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.DistinguishedPowerSeriesLift.liftLocalization_apply, hθxa, ← map_pow]
    congr 1
    rw [mul_pow, ← map_pow (algebraMap (WittVector p O) (MvPowerSeries (Fin n) (WittVector p O))),
      ← map_pow (WittVector.teichmuller p)]
  have hcN : c0 ^ N ≠ 0 := fun h0 => pow_ne_zero N (fun h1 => hc0 (Vp.eq_zero _ h1))
    (by rw [← map_pow, h0, Valuation.map_zero])
  obtain ⟨-, b, -, hQb, hPb⟩ := Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.divisorOfTeichmullerMulUnitNormConst Vp n π₀ (c0 ^ N) h gm gm' (w0 ^ N) hv hcN
    (hw0.pow N) hrel ε ψ hψ
  refine ⟨b, ?_, ?_, ?_⟩
  · intro hb
    rw [hb, Valuation.map_zero] at hQb
    exact not_lt_zero hQb
  · rw [untiltFieldNorm_eval_sub_eq_untiltNorm (hRP' ⟨mm, hmR⟩) hPξ' hgm hPm _]
    exact_mod_cast hPb
  · rw [untiltFieldNorm_eval_sub_eq_untiltNorm (hRQ' ⟨mm, hmR⟩) hQξ hgm hQm _]
    exact_mod_cast hQb

end
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.EvaluationAtCenter
