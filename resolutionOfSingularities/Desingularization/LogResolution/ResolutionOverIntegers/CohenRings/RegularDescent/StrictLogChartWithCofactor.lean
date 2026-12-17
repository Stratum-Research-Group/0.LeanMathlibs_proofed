import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.HomogeneousCofactorChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.FaithfulChartData
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.StrictChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LexGrading
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis
namespace HomogeneousChartData

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.GradedEtalePresentation IsLocalRing Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CompletedCoordinateChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.NilpotentLifting Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusIdealRefinement

universe u

theorem exists_strictLogChart_with_cofactor_of_isSMulRegular (p : ℕ) [Fact p.Prime] (hFL : FlatPAdicLiftExists.{u} p) (hCN : AdicCompletionNoetherian.{u})
    {R : Type u} [CommRing R] [IsNoetherianRing R] {n : ℕ} (xs : Finset (Fin n)) (hxs : xs.Nonempty)
    (α : Fin n → ℕ) (hpos : ∀ i ∈ xs, 1 ≤ α i) (hzero : ∀ i ∉ xs, α i = 0)
    (tR : Fin n → R) (g : R) (hpg : (p : R) = Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CompletedCoordinateChart.monomial tR α * g) (hreg : IsSMulRegular R (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CompletedCoordinateChart.monomial tR α))
    {Rb : Type u} [CommRing Rb] [CharP Rb p] [IsNoetherianRing Rb] (tb : Fin n → Rb) (htb : IsPBasisOfRing p tb)
    (e : Rb ⧸ Ideal.span {Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CompletedCoordinateChart.monomial tb α} ≃+* R ⧸ Ideal.span {Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CompletedCoordinateChart.monomial tR α})
    (he : ∀ i, e (Ideal.Quotient.mk _ (tb i)) = Ideal.Quotient.mk _ (tR i)) :
    ∃ (S : Type u) (_ : CommRing S) (C : StrictLogChart p n S) (E : ChartOfAffine C R (Ideal.span {∏ i, tR i ^ C.α i})),
      C.xs = xs ∧ C.α = α ∧ (∀ i, E.ι (tR i) = Ideal.Quotient.mk _ (C.coord i)) ∧
      E.ι g = Ideal.Quotient.mk _ C.g := by
  obtain ⟨S0, inst, t0, e0, hF0, hN0, ht0⟩ := exists_isPBasisPair_noetherian_lift p hFL tb htb
  letI := inst
  haveI := hN0
  obtain ⟨hF, hN⟩ := isPBasisPair_completedCoord_and_isNoetherianRing p t0 α hCN hF0
  haveI := hN
  obtain ⟨ψ, g', hψs, hψt, hψg, hker⟩ := exists_surjective_adicCompletion_ker_eq_span p (completedCoord p t0 α) hF α (isAdicComplete_completedCoordRing p t0 α) tR g hpg hreg
    (completedRingToQuotient p α tb e0 tR e t0 ht0) (completedRingToQuotient_surjective p α tb e0 tR e t0 ht0) (mem_span_of_completedRingToQuotient_eq_zero p α tb e0 tR e t0 ht0)
    (completedRingToQuotient_completedCoord p α tb e0 tR e t0 ht0 he)
  set C := completedChart p t0 α hF hN xs hxs hpos hzero g' with hC
  have hψx : ψ C.monomial = algebraMap R _ (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CompletedCoordinateChart.monomial tR C.α) := by
    rw [hC, completedChart_monomial, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CompletedCoordinateChart.map_monomial]
    simp only [hψt]
    rw [← Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CompletedCoordinateChart.map_monomial]
    rfl
  have hker' : RingHom.ker ψ = Ideal.span {C.definingEquation p} := by
    rw [hker, StrictLogChart.definingEquation, hC, completedChart_monomial]
    rfl
  refine ⟨CompletedCoordRing p t0 α, inferInstance, C, fChartOfSurjective p C tR ψ hψs hψx hker', rfl, rfl, fun i => ?_, ?_⟩
  · apply fChartOfSurjective_toQuotient
    have hCt : ∀ i, C.coord i = completedCoord p t0 α i := fun i => completedChart_coord p t0 α hF hN xs hxs hpos hzero g' i
    rw [hCt]
    exact (hψt i).symm
  · apply fChartOfSurjective_toQuotient
    exact hψg.symm

def ExistsHomogeneousChartData (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p] (red : Λ →+* κ) (e m : ℕ) (s : Fin e → Λ)
    (t : Fin m → Λ) (φ : Λ →+* Λ), Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Λ p κ red s t φ →
  ∀ (K : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K] (j : ℕ) (F : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.InvertibleBoundaryVariety Λ K j p t)
    (W U : PointSpace Λ K) (R : Subalgebra Λ K),
    F.IsBlowupModel W → IsOpenSubspace U W → F.G.IsCoveredByHomogeneousCharts U → R ∈ U → IsStrictNormalCrossingsPrincipal (pullback F.X F.π) R → (1 : K) ∉ pullback F.X F.π R →
    ∃ (A : Subalgebra Λ K) (n : ℕ) (xs : Finset (Fin n)) (α : Fin n → ℕ) (tA : Fin n → A) (g : A)
      (Rb : Type u) (_ : CommRing Rb) (_ : CharP Rb p) (_ : IsNoetherianRing Rb) (tb : Fin n → Rb)
      (eb : Rb ⧸ Ideal.span {Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CompletedCoordinateChart.monomial tb α} ≃+* A ⧸ Ideal.span {Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CompletedCoordinateChart.monomial tA α}) (wt : Fin n → Fin j → ℤ) (gw : Fin j → ℤ),
      Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart A ∧ spec A ⊆ U ∧ R ∈ spec A ∧ xs.Nonempty ∧ (∀ i ∈ xs, 1 ≤ α i) ∧ (∀ i ∉ xs, α i = 0) ∧
      (p : A) = Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CompletedCoordinateChart.monomial tA α * g ∧ IsSMulRegular A (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CompletedCoordinateChart.monomial tA α) ∧
      (∀ R' ∈ spec A, pullback F.X F.π R' = spanIn R' {((Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CompletedCoordinateChart.monomial tA α : A) : K)}) ∧
      (∀ R' ∈ spec A, (1 : K) ∉ pullback F.X F.π R' → DimAddPDegreeEq p R' n) ∧
      IsPBasisOfRing p tb ∧ (∀ i, eb (Ideal.Quotient.mk _ (tb i)) = Ideal.Quotient.mk _ (tA i)) ∧
      F.G.IsHomogeneous A ∧ (∀ i, ((tA i : A) : K) ∈ F.G.pc (wt i)) ∧ ((g : A) : K) ∈ F.G.pc gw ∧ gw + ∑ i, α i • wt i = 0

end HomogeneousChartData
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis
