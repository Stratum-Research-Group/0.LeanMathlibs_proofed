import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.ToricAdicCharts.BoundaryDenominator
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.ToricAdicCharts.BoundaryPrimeOfMaximal
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.ToricAdicCharts.CompletedBaseChangeChart
universe u
open scoped TensorProduct BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.ToricTensorChart
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.ToricBaseChange Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts

section
variable {Λ : Type u} [CommRing Λ] {K : Type u} [Field K] [Algebra Λ K] {p : ℕ} [Fact p.Prime] {A : Subalgebra Λ K} {r : ℕ}
  {Q : AddSubmonoid (Fin r → ℤ)} {e : Fin r → Kˣ} {α β : Fin r → ℤ} (T : ToricAdicChart p A Q e α β) {Q' : AddSubmonoid (Fin r → ℤ)}
  (hQ : Q ≤ Q') (hQ'T : IsToric Q')
  (hToricFPairFlatOverMonoidAlgebra : ToricFPairFlatOverMonoidAlgebra.{u} p) (hCN : AdicCompletionNoetherian.{u}) (hRP : FormallyEtaleOfRelativelyPerfect.{u, u} p) (hCR : AdicCompletionIsRelativelyPerfect.{u} p)
  (hFL : FormallyEtaleOfFormallyEtaleModNilpotent.{u, u, u})

noncomputable def adjoinedChart :
    letI := algebraMonoidAlgebra T.T.toToricFPair; letI := ToricCompletedBaseChange.monoidAlgebraAlgebraOfHom.{u} (AddSubmonoid.inclusion hQ)
    ToricAdicChartPair p Q' T.c (AdicCompletion (primeAndMonomialIdeal p T.T.toToricFPair (AddSubmonoid.inclusion hQ) (AddSubmonoid.inclusion hQ T.T.α)) (ToricCompletedBaseChange.CompletedBaseChange p Q Q' T.S)) :=
  completedBaseChangeChart (Fact.out) hToricFPairFlatOverMonoidAlgebra hCN hRP hCR hFL T.T hQ'T (AddSubmonoid.inclusion hQ) (AddSubmonoid.inclusion hQ T.T.α)

noncomputable def toAdjoinedChart :
    letI := algebraMonoidAlgebra T.T.toToricFPair; letI := ToricCompletedBaseChange.monoidAlgebraAlgebraOfHom.{u} (AddSubmonoid.inclusion hQ)
    T.S →+* AdicCompletion (primeAndMonomialIdeal p T.T.toToricFPair (AddSubmonoid.inclusion hQ) (AddSubmonoid.inclusion hQ T.T.α)) (ToricCompletedBaseChange.CompletedBaseChange p Q Q' T.S) :=
  (baseChangeToCompletion T.T.toToricFPair (AddSubmonoid.inclusion hQ) (AddSubmonoid.inclusion hQ T.T.α)).comp (baseChangeIncludeRight T.T.toToricFPair (AddSubmonoid.inclusion hQ))

theorem adjoinedChart_boundaryEquation : (adjoinedChart T hQ hQ'T hToricFPairFlatOverMonoidAlgebra hCN hRP hCR hFL).boundaryEquation = toAdjoinedChart T hQ T.T.boundaryEquation :=
  completedBaseChangeChart_boundaryEquation _ _ _ _ _ _ _ _ _

noncomputable def quotientToAdjoinedChart : T.S ⧸ Ideal.span {T.T.boundaryEquation} →+* _ ⧸ Ideal.span {(adjoinedChart T hQ hQ'T hToricFPairFlatOverMonoidAlgebra hCN hRP hCR hFL).boundaryEquation} :=
  Ideal.quotientMap _ (toAdjoinedChart T hQ) (by
    rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, Ideal.mem_comap, ← adjoinedChart_boundaryEquation T hQ hQ'T hToricFPairFlatOverMonoidAlgebra hCN hRP hCR hFL]
    exact Ideal.subset_span rfl)

theorem quotientToAdjoinedChart_mk (s : T.S) : quotientToAdjoinedChart T hQ hQ'T hToricFPairFlatOverMonoidAlgebra hCN hRP hCR hFL (Ideal.Quotient.mk _ s) = Ideal.Quotient.mk _ (toAdjoinedChart T hQ s) :=
  rfl

noncomputable def toAdjoinedChartQuotient : ToricTensor T hQ →+* _ ⧸ Ideal.span {(adjoinedChart T hQ hQ'T hToricFPairFlatOverMonoidAlgebra hCN hRP hCR hFL).boundaryEquation} :=
  lift T hQ ((Ideal.Quotient.mk _).comp (monoidAlgebraLift (adjoinedChart T hQ hQ'T hToricFPairFlatOverMonoidAlgebra hCN hRP hCR hFL).χ))
    ((quotientToAdjoinedChart T hQ hQ'T hToricFPairFlatOverMonoidAlgebra hCN hRP hCR hFL).comp T.O.ι) (fun q => by
      letI := algebraMonoidAlgebra T.T.toToricFPair; letI := ToricCompletedBaseChange.monoidAlgebraAlgebraOfHom.{u} (AddSubmonoid.inclusion hQ)
      simp only [RingHom.comp_apply]
      rw [monoidAlgebraLift_single, show monomialHom T (Multiplicative.ofAdd q) = ⟨unitMonomial e (q : Fin r → ℤ), T.emem q q.2⟩ from rfl,
        T.echi q, quotientToAdjoinedChart_mk]
      congr 1
      show baseChangeToCompletion T.T.toToricFPair (AddSubmonoid.inclusion hQ) (AddSubmonoid.inclusion hQ T.T.α)
        (AddMonoidAlgebra.single (AddSubmonoid.inclusion hQ q) (1 : ULiftInt.{u}) ⊗ₜ[AddMonoidAlgebra ULiftInt.{u} Q] (1 : T.S)) = _
      rw [includeLeft_single_map_eq_includeRight_character]; rfl)

theorem toAdjoinedChartQuotient_includeMonoidAlgebra (m : AddMonoidAlgebra ULiftInt.{u} Q') : toAdjoinedChartQuotient T hQ hQ'T hToricFPairFlatOverMonoidAlgebra hCN hRP hCR hFL (includeMonoidAlgebra T hQ m) =
    Ideal.Quotient.mk _ (monoidAlgebraLift (adjoinedChart T hQ hQ'T hToricFPairFlatOverMonoidAlgebra hCN hRP hCR hFL).χ m) := lift_includeMonoidAlgebra T hQ _ _ _ m

theorem toAdjoinedChartQuotient_includeChart (a : A) : toAdjoinedChartQuotient T hQ hQ'T hToricFPairFlatOverMonoidAlgebra hCN hRP hCR hFL (includeChart T hQ a) =
    quotientToAdjoinedChart T hQ hQ'T hToricFPairFlatOverMonoidAlgebra hCN hRP hCR hFL (T.O.ι a) := lift_includeChart T hQ _ _ _ a

theorem toAdjoinedChartQuotient_includeMonoidAlgebra_eq_baseChange (m : AddMonoidAlgebra ULiftInt.{u} Q') : toAdjoinedChartQuotient T hQ hQ'T hToricFPairFlatOverMonoidAlgebra hCN hRP hCR hFL (includeMonoidAlgebra T hQ m) =
    Ideal.Quotient.mk _ (baseChangeToCompletion T.T.toToricFPair (AddSubmonoid.inclusion hQ) (AddSubmonoid.inclusion hQ T.T.α) (baseChangeIncludeLeft T.T.toToricFPair (AddSubmonoid.inclusion hQ) m)) := by
  rw [toAdjoinedChartQuotient_includeMonoidAlgebra]
  congr 1
  exact congrArg (fun F : AddMonoidAlgebra ULiftInt.{u} Q' →+* _ => F m)
    (monoidAlgebraLift_completedBaseChangeChart_character (Fact.out) hToricFPairFlatOverMonoidAlgebra hCN hRP hCR hFL T.T hQ'T (AddSubmonoid.inclusion hQ) (AddSubmonoid.inclusion hQ T.T.α))

theorem toAdjoinedChartQuotient_boundaryMonomial : toAdjoinedChartQuotient T hQ hQ'T hToricFPairFlatOverMonoidAlgebra hCN hRP hCR hFL (includeChart T hQ (boundaryMonomial T)) =
    Ideal.Quotient.mk _ ((adjoinedChart T hQ hQ'T hToricFPairFlatOverMonoidAlgebra hCN hRP hCR hFL).χ (Multiplicative.ofAdd ⟨β, hQ T.βint.1⟩)) := by
  have hb : includeChart T hQ (boundaryMonomial T) = includeMonoidAlgebra T hQ (AddMonoidAlgebra.single ⟨β, hQ T.βint.1⟩ 1) :=
    (includeMonoidAlgebra_single_inclusion T hQ ⟨β, T.βint.1⟩).symm
  rw [hb, toAdjoinedChartQuotient_includeMonoidAlgebra, monoidAlgebraLift_single]

include hQ'T in
theorem toAdjoinedChartQuotient_eq_zero_of_toField_eq_zero (x : ToricTensor T hQ) (hx : toField T hQ x = 0) : toAdjoinedChartQuotient T hQ hQ'T hToricFPairFlatOverMonoidAlgebra hCN hRP hCR hFL x = 0 := by
  obtain ⟨N, hN⟩ := exists_boundaryMonomial_pow_mul_eq_zero_of_toField_eq_zero T hQ x hx
  have h1 := congrArg (toAdjoinedChartQuotient T hQ hQ'T hToricFPairFlatOverMonoidAlgebra hCN hRP hCR hFL) hN
  rw [map_mul, map_pow, toAdjoinedChartQuotient_boundaryMonomial, map_zero] at h1
  exact eq_zero_of_character_pow_mul_eq_zero _ _ N _ h1

end
end Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.ToricTensorChart
