import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.GradedDoubleCharts.ChartLiftChartForm
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence
namespace TiltIntegrality
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance NNReal
universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem norm_eq_of_span_singleton_eq (V : PerfectCompleteValuation p O) {ξ ξ₂ : WittVector p O} (h : Ideal.span {ξ} = Ideal.span {ξ₂}) :
    untiltNorm V ξ = untiltNorm V ξ₂ := by
  funext x
  unfold untiltNorm
  congr 2
  ext c
  simp only [Set.mem_ofPred_eq, Set.insert_eq, Ideal.span_union, h]

theorem valuationUniformizerEq (V : PerfectCompleteValuation p O) (Λ K κ Kb : Type u) [CommRing Λ] [Field K] [Algebra Λ K] [CommRing κ] [Field Kb]
    [Algebra κ Kb] {m : ℕ} (t : Fin m → Λ) : ValuationUniformizerEq V Λ K κ Kb t := by
  intro D P τP hc
  obtain ⟨j, τ, hj, hτ, hcr⟩ := hc
  have hN := Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V
  obtain ⟨hR, -, -, hspan, hη⟩ := hj
  obtain ⟨hTm, hmul, hadd, -, -, -, -, -, -, hunit, -⟩ := hN P.ξ P.dist
  let μ : WittVector p O →* ℝ≥0 := { toFun := untiltNorm V P.ξ, map_one' := hunit 1 isUnit_one, map_mul' := hmul }
  have hneg : ∀ x, untiltNorm V P.ξ (-x) = untiltNorm V P.ξ x := fun x => by
    rw [neg_eq_neg_one_mul, hmul, hunit _ isUnit_one.neg, one_mul]
  have hxa : τ D.C.monomial = boundaryMonomialAt D.C τ := by
    rw [boundaryMonomialAt, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart.monomial, map_prod]; simp only [map_pow]
  have hT : τP.seminorm ((D.πRb : D.Rb) : Kb) = V.v (boundaryMonomialAt D.C τ) := by
    obtain ⟨hRb, -, hηb⟩ := hτ
    rw [TiltPoint.seminorm, dif_pos (hRb D.πRb), hηb D.πRb D.C.monomial D.hπb.symm, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.ExistsChartFormOfTiltPoint.norm_algebraMap V, hxa]
  rw [hT, UntiltPoint.seminorm, dif_pos (hR D.πR), hη D.πR D.C.monomial D.hπ.symm,
    Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltFieldNorm.untiltFieldNorm_algebraMap V P.ξ hN P.dist, Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltFieldNorm.untiltRingNorm_mk V P.ξ hN P.dist]
  congr 1
  have e1 : untiltNorm V P.ξ (j D.C.monomial) = ∏ i, untiltNorm V P.ξ (j (D.C.coord i)) ^ D.C.α i := by
    have : untiltNorm V P.ξ (j D.C.monomial) = μ (j D.C.monomial) := rfl
    rw [this, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart.monomial, map_prod j, map_prod μ]
    simp only [map_pow]
    rfl
  have e2 : V.v (boundaryMonomialAt D.C τ) = ∏ i, V.v (τ (D.C.coord i)) ^ D.C.α i := by
    rw [boundaryMonomialAt, map_prod]; simp only [map_pow]
  rw [e1, e2]
  refine Finset.prod_congr rfl fun i _ => ?_
  by_cases hi : i ∈ D.C.xs
  · have hd := hcr.2.1 i hi
    rw [norm_eq_of_span_singleton_eq V hspan] at hd
    have hα := D.C.α_pos i hi
    have ha0 : τ (D.C.coord i) ≠ 0 := fun h => hcr.1.1 (by
      rw [boundaryMonomialAt]; exact Finset.prod_eq_zero (Finset.mem_univ i) (by rw [h, zero_pow (by omega)]))
    have hva : 0 < V.v (τ (D.C.coord i)) := pos_iff_ne_zero.2 (fun h => ha0 (V.eq_zero _ h))
    have hlt : untiltNorm V P.ξ (j (D.C.coord i) - WittVector.teichmuller p (τ (D.C.coord i))) <
        untiltNorm V P.ξ (WittVector.teichmuller p (τ (D.C.coord i))) := by
      rw [hTm]
      calc _ ≤ V.v (boundaryMonomialAt D.C τ) * V.v (τ (D.C.coord i)) := hd
        _ < 1 * V.v (τ (D.C.coord i)) := mul_lt_mul_of_pos_right hcr.1.2 hva
        _ = V.v (τ (D.C.coord i)) := one_mul _
    have h1 : untiltNorm V P.ξ (j (D.C.coord i)) ≤ untiltNorm V P.ξ (WittVector.teichmuller p (τ (D.C.coord i))) := by
      have := hadd (WittVector.teichmuller p (τ (D.C.coord i)))
        (j (D.C.coord i) - WittVector.teichmuller p (τ (D.C.coord i)))
      rw [add_sub_cancel] at this
      exact this.trans (max_le le_rfl hlt.le)
    have h2 : untiltNorm V P.ξ (WittVector.teichmuller p (τ (D.C.coord i))) ≤ untiltNorm V P.ξ (j (D.C.coord i)) := by
      have := hadd (j (D.C.coord i)) (-(j (D.C.coord i) - WittVector.teichmuller p (τ (D.C.coord i))))
      rw [show j (D.C.coord i) + -(j (D.C.coord i) - WittVector.teichmuller p (τ (D.C.coord i))) =
        WittVector.teichmuller p (τ (D.C.coord i)) by ring, hneg] at this
      rcases le_max_iff.1 this with h | h
      · exact h
      · exact absurd h (not_le.2 hlt)
    rw [le_antisymm h1 h2, hTm]
  · rw [D.C.α_zero i hi, pow_zero, pow_zero]

section
variable {Λ K κ Kb : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [Field κ] [Field Kb] [Algebra κ Kb]
  {m : ℕ} {t : Fin m → Λ} {V : PerfectCompleteValuation p O} {jj r : ℕ} (T : TiltPairWithChartBasis V Λ K κ Kb t jj)
  (AA : Subalgebra Λ K) (AAb : Subalgebra κ Kb) (α : Fin r → ℕ) (X : Fin r → AA) (Xb : Fin r → AAb)
  (eκ : AA ⧸ Ideal.span {∏ i, X i ^ α i} ≃+* AAb ⧸ Ideal.span {∏ i, Xb i ^ α i})

theorem isChartLift_iff_isChartForm [IsLocalRing Λ] [CharP κ p] {red₀ : Λ →+* κ} {ee : ℕ} {s : Fin ee → Λ} {φ : Λ →+* Λ}
    (hB : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Λ p κ red₀ s t φ) (hAC : MonicPolynomialsHaveRoots V)
    (hTie : ∀ D ∈ T.ch, IsDoubleChartOfTilt AA AAb α X Xb eκ D) :
    ∀ D ∈ T.ch, ∀ D' ∈ T.ch, ∀ (P : UntiltPoint V Λ K t) (τP : TiltPoint V κ Kb), D'.Corresponds V P τP →
      ((∃ j, D.IsChartLift V P j) ↔ (∃ τ, D.IsChartForm V τP τ)) :=
  isChartLift_iff_isChartForm_of_valuationUniformizerEq T AA AAb α X Xb eκ hB hAC (valuationUniformizerEq V Λ K κ Kb t) hTie
end

end TiltIntegrality
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence
