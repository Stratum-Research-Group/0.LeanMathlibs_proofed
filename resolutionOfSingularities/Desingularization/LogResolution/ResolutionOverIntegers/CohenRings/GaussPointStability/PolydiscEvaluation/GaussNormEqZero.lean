import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.PolydiscEvaluation.GaussNormConstantCoeff
open scoped BigOperators
open NNReal
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.PolydiscEvaluation
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.LaurentGaussNorm Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.PolydiscEvaluation.LaurentExpansion
open Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentSectionEvaluation (castExponents castExponents_apply castExponents_injective inv_mul_sq)
universe u

namespace LaurentExpansion
section
variable {k K K' : Type u} [CommRing k] [Field K] [Algebra k K] [Field K'] [Algebra k K'] [Algebra K K']
  [IsScalarTower k K K']
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {V : PerfectCompleteValuation p O} {F₀ : EquivariantBoundaryVariety k K 0} {N l : ℕ} {X' : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase F₀ l K'} {m : ℕ} {t : Fin m → k}
  {P : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltPoint V k K' t}

theorem eq_zero_of_gaussNorm_eq_zero (hC : UntiltFieldIsValued V) (hN : UntiltNormIsValuation V) (S : PolydiscData V F₀ N X' P)
    (hR : S.chartRing ≤ laurentSubalgebra (k := k) S.c X'.v)
    (hEv : ∀ q : PolydiscPoint p O S.c.n l, IsOpenUnitBallPoint V q.1 q.2.1 → ∀ ξ : WittVector p O, IsDistinguished V ξ →
      q.2.1 (distinguishedPowerSeries S.tiltUniformizer S.h) ∈ Ideal.span {ξ} →
        ∃ e : laurentSubalgebra (k := k) S.c X'.v →+* UntiltField V ξ, IsEvalAt V S.c S.J S.vb X'.v q ξ e)
    (hGaussNormNeZeroOfLocal : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GaussNormNeZeroOfLocal V S.c.n S.c.S) (hstep : EqZeroOfUnitMulEqZeroInCompletion k) (hk : IsNoetherianRing k)
    (hN1 : 1 ≤ N) (E : K' → LaurentPowerSeries p O S.c.n l) (hE : IsLaurentRepresentation S E) (a : K') (ha : a ∈ S.chartRing)
    (hg : laurentGaussNorm V S.tiltUniformizer S.ρ S.h (E a) = 0) : a = 0 := by
  have hπ := v_tiltUniformizer_lt_one S
  have hρv := S.ρval
  have hρ1 : V.v S.ρ < 1 := by rw [hρv]; exact pow_lt_one₀ zero_le hπ (by omega)
  have hρ0 : S.ρ ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hρv
    exact tiltUniformizer_ne_zero S (V.eq_zero _ ((pow_eq_zero_iff (by omega)).mp hρv.symm))
  obtain ⟨B, M, D, hB⟩ := exists_mul_eq_evalPolynomial_of_mem_laurentSubalgebra (k := k) S.c X'.v a (hR ha)
  have h3 : ∀ q : PolydiscPoint p O S.c.n l, IsOpenUnitBallPoint V q.1 q.2.1 → Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ballRadius V q.1 ≤ V.v S.ρ →
      untiltNorm V (q.2.1 (distinguishedPowerSeries S.tiltUniformizer S.h)) (evalLaurent (laurentOfPolynomial S.c S.J S.vb B) q) = 0 := by
    intro q hq hrad
    have hξ := isDistinguished_map_distinguishedPowerSeries S q.1 q.2.1 hq
    have L := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GaussNormBallPoints.gaussNormLaurentIsLUB V S.c.n S.tiltUniformizer S.ρ S.h l (E a) hπ hρ0 hρ1
    have hv0 : laurentNormAt V S.tiltUniformizer S.h (E a) q ≤ laurentGaussNorm V S.tiltUniformizer S.ρ S.h (E a) := L.1 ⟨q, ⟨hq, hrad⟩, rfl⟩
    have hv : laurentNormAt V S.tiltUniformizer S.h (E a) q = 0 := le_antisymm (hv0.trans hg.le) zero_le
    obtain ⟨e, he⟩ := hEv q hq _ hξ (Ideal.subset_span rfl)
    have hea := hE a ha (hR ha) q hq _ hξ (Ideal.subset_span rfl) e he
    have hz : evalLaurent (E a) q ∈ Ideal.span {q.2.1 (distinguishedPowerSeries S.tiltUniformizer S.h)} := ((hN _ hξ).2.2.2.2.1 _).mp hv
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr hz, map_zero] at hea
    have h1 := eval_evalPolynomial_eq_evalLaurent S.c S.J S.vb X'.v q _ e he B
    rw [eval_evalPolynomial_eq S e a (hR ha) B M D hB, hea, zero_mul, zero_mul] at h1
    have h2 := congrArg (untiltFieldNorm V _) h1
    rw [untiltFieldNorm_zero hC hξ, untiltFieldNorm_algebraMap_mk hC hξ] at h2
    exact h2.symm
  have h4 : ∀ m, gaussNorm V (rescaleByTeichmuller S.ρ (distinguishedPowerSeries S.tiltUniformizer S.h)) (rescaleByTeichmuller S.ρ (laurentOfPolynomial S.c S.J S.vb B m)) = 0 := by
    intro m
    by_cases hm : m ∈ (laurentOfPolynomial S.c S.J S.vb B).support
    · have L := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GaussNormBallPoints.gaussNormLaurentIsLUB V S.c.n S.tiltUniformizer S.ρ S.h l (laurentOfPolynomial S.c S.J S.vb B) hπ hρ0 hρ1
      have hsup : (laurentOfPolynomial S.c S.J S.vb B).support.sup
          (fun J => gaussNorm V (rescaleByTeichmuller S.ρ (distinguishedPowerSeries S.tiltUniformizer S.h)) (rescaleByTeichmuller S.ρ (laurentOfPolynomial S.c S.J S.vb B J))) ≤ 0 := by
        apply L.2
        rintro _ ⟨q, ⟨hq, hrad⟩, rfl⟩
        exact le_of_eq (h3 q hq hrad)
      exact le_antisymm ((Finset.le_sup (f := fun J => gaussNorm V (rescaleByTeichmuller S.ρ (distinguishedPowerSeries S.tiltUniformizer S.h))
        (rescaleByTeichmuller S.ρ (laurentOfPolynomial S.c S.J S.vb B J))) hm).trans hsup) zero_le
    · rw [Finsupp.notMem_support_iff.mp hm, map_zero, gaussNorm_zero]
  have h7 : ∀ m0 : Fin l →₀ ℕ, toExtensionField (K' := K') S.c (B.coeff m0) = 0 := by
    intro m0
    have h := h4 (castExponents m0)
    rw [laurentOfPolynomial_castExponents, map_mul, Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.GaussNormMultiplicativity.rescaleByTeichmuller_algebraMap,
      Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GaussNormBallPoints.gaussNormMultiplicative V S.c.n S.tiltUniformizer S.ρ S.h _ _ hπ hρ0 hρ1
        (Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.GaussNormMultiplicativity.isRestricted_rescaleByTeichmuller V hρ1 _) (Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.GaussNormMultiplicativity.isRestricted_algebraMap V _)] at h
    rcases mul_eq_zero.mp h with h0 | h0
    · exact toExtensionField_eq_zero_of_gaussNorm_eq_zero S hGaussNormNeZeroOfLocal hstep hk S.ρ hρ0 hρ1 _ _ (mk_liftFromChartRing S.c _) h0
    · exfalso
      have hv : V.v (∏ i, S.vb i ^ m0 i) ≠ 0 := by
        rw [map_prod]
        exact Finset.prod_ne_zero_iff.mpr fun j _ => by rw [map_pow]; exact pow_ne_zero _ (v_varTilt_ne_zero hC hN S j)
      exact gaussNorm_teichmuller_ne_zero S.tiltUniformizer S.ρ S.h hπ hρ0 hρ1 (isDistinguished_map_distinguishedPowerSeries S _ _ (isOpenUnitBallPoint_constantCoeffAlgHom S.c.n)) hN _
        (fun hc => hv (by rw [hc, map_zero])) h0
  have hev : evalPolynomial S.c X'.v B = 0 := by
    rw [evalPolynomial, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_eq']
    exact Finset.sum_eq_zero fun m _ => by rw [chartAlgebraMap_apply, h7 m, zero_mul]
  rw [hev] at hB
  have hπne := toExtensionField_boundaryMonomial_ne_zero hC hN S
  have hvne : (∏ i, X'.v i) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ => var_ne_zero hC hN S j
  rcases mul_eq_zero.mp hB with h | h
  · rcases mul_eq_zero.mp h with h' | h'
    · exact h'
    · exact absurd (eq_zero_of_pow_eq_zero h') hπne
  · exact absurd (eq_zero_of_pow_eq_zero h) hvne
end
end LaurentExpansion

theorem eq_zero_of_gaussNorm_eq_zero {k : Type u} [CommRing k] [IsLocalRing k] (hEv : ExistsEvalAtPolydiscPoint k) (hR : ChartRingLeLaurentSubalgebra k)
    (hGaussNormNeZeroOfLocal : ∀ (p : ℕ) [Fact p.Prime] (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p] (V : PerfectCompleteValuation p O) (n : ℕ)
      (S : Type u) [CommRing S], Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GaussNormNeZeroOfLocal V n S) (hstep : EqZeroOfUnitMulEqZeroInCompletion k) : GaussNormNeZeroOfNeZero k := by
  intro K K' _ _ _ _ _ _ _ _ p _ O _ _ _ V κ _ _ red e₀ mt s₀ t₀ φ₀ hB hAC hCy F₀ N l X' hbase P hP S E hE a ha ha0 hg
  have hN := Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V
  have hRS := hR K K' p O V κ red e₀ mt s₀ t₀ φ₀ hB hAC hCy F₀ N l X' hbase P hP S
  have hEvS := fun q hq ξ hξ hΦ => hEv K K' p O V κ red e₀ mt s₀ t₀ φ₀ hB hAC hCy F₀ N l X' hbase P hP S q hq ξ hξ hΦ
  exact ha0 (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.PolydiscEvaluation.LaurentExpansion.eq_zero_of_gaussNorm_eq_zero hCy hN S hRS hEvS (hGaussNormNeZeroOfLocal p O V S.c.n S.c.S) hstep hB.noeth hbase.1 E hE a ha hg)

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.PolydiscEvaluation
