import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.ToricAdicCharts.MonoidAlgebraTensor
universe u
open scoped TensorProduct BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts
namespace MonomialBaseChange
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts
open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.ToricBaseChange (monoidAlgebraLift monoidAlgebraLift_single baseChangeIncludeRight primeAndMonomialIdeal baseChangeToCompletion baseChangeIncludeLeft baseChangeLift baseChangeLift_baseChangeIncludeLeft baseChangeLift_baseChangeIncludeRight includeLeft_single_map_eq_includeRight_character)

section
variable {Λ : Type u} [CommRing Λ] {K K' : Type u} [Field K] [Algebra Λ K] [Field K'] [Algebra K K'] [Algebra Λ K']
  [IsScalarTower Λ K K'] {p : ℕ} [Fact p.Prime] {A : Subalgebra Λ K} {r l : ℕ} {Q : AddSubmonoid (Fin r → ℤ)}
  {e : Fin r → Kˣ} {α β : Fin r → ℤ} (T : ToricAdicChart p A Q e α β) {Q' : AddSubmonoid (Fin (r + l) → ℤ)}
  (hQ : ∀ q ∈ Q, Fin.append q 0 ∈ Q') (hQ'T : IsToric Q') (hα' : Fin.append α 0 ∈ Q') (tt : Fin l → K'ˣ)
  (hToricFPairFlat : ToricFPairFlatOverMonoidAlgebra.{u} p) (hCN : AdicCompletionNoetherian.{u}) (hRP : FormallyEtaleOfRelativelyPerfect.{u, u} p) (hCR : AdicCompletionIsRelativelyPerfect.{u} p)
  (hFL : FormallyEtaleOfFormallyEtaleModNilpotent.{u, u, u})

theorem appendZeroSubmonoidHom_uniformizerExponent : (appendZeroSubmonoidHom hQ T.T.α : Q') = ⟨Fin.append α 0, hα'⟩ := Subtype.ext (by rw [coe_appendZeroSubmonoidHom_apply, T.hα])

noncomputable def baseChangeChart :
    letI := algebraMonoidAlgebra T.T.toToricFPair; letI := ToricCompletedBaseChange.monoidAlgebraAlgebraOfHom.{u} (appendZeroSubmonoidHom hQ)
    ToricAdicChartPair p Q' T.c (AdicCompletion (primeAndMonomialIdeal p T.T.toToricFPair (appendZeroSubmonoidHom hQ) (appendZeroSubmonoidHom hQ T.T.α)) (ToricCompletedBaseChange.CompletedBaseChange p Q Q' T.S)) :=
  completedBaseChange (Fact.out) hToricFPairFlat hCN hRP hCR hFL T.T hQ'T (appendZeroSubmonoidHom hQ) (appendZeroSubmonoidHom hQ T.T.α)

noncomputable def toBaseChangeCompletion :
    letI := algebraMonoidAlgebra T.T.toToricFPair; letI := ToricCompletedBaseChange.monoidAlgebraAlgebraOfHom.{u} (appendZeroSubmonoidHom hQ)
    T.S →+* AdicCompletion (primeAndMonomialIdeal p T.T.toToricFPair (appendZeroSubmonoidHom hQ) (appendZeroSubmonoidHom hQ T.T.α)) (ToricCompletedBaseChange.CompletedBaseChange p Q Q' T.S) :=
  (baseChangeToCompletion T.T.toToricFPair (appendZeroSubmonoidHom hQ) (appendZeroSubmonoidHom hQ T.T.α)).comp (baseChangeIncludeRight T.T.toToricFPair (appendZeroSubmonoidHom hQ))

theorem baseChangeChart_boundaryEquation : (baseChangeChart T hQ hQ'T hToricFPairFlat hCN hRP hCR hFL).boundaryEquation = toBaseChangeCompletion T hQ T.T.boundaryEquation :=
  completedBaseChange_boundaryEquation _ _ _ _ _ _ _ _ _

theorem baseChangeChart_uniformizerCharacter : (baseChangeChart T hQ hQ'T hToricFPairFlat hCN hRP hCR hFL).uniformizerCharacter = toBaseChangeCompletion T hQ T.T.uniformizerCharacter :=
  completedBaseChange_uniformizerCharacter _ _ _ _ _ _ _ _ _

noncomputable def quotientToBaseChangeQuotient : T.S ⧸ Ideal.span {T.T.boundaryEquation} →+* _ ⧸ Ideal.span {(baseChangeChart T hQ hQ'T hToricFPairFlat hCN hRP hCR hFL).boundaryEquation} :=
  Ideal.quotientMap _ (toBaseChangeCompletion T hQ) (by
    rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, Ideal.mem_comap, ← baseChangeChart_boundaryEquation T hQ hQ'T hToricFPairFlat hCN hRP hCR hFL]
    exact Ideal.subset_span rfl)

theorem quotientToBaseChangeQuotient_mk (s : T.S) : quotientToBaseChangeQuotient T hQ hQ'T hToricFPairFlat hCN hRP hCR hFL (Ideal.Quotient.mk _ s) = Ideal.Quotient.mk _ (toBaseChangeCompletion T hQ s) :=
  rfl

noncomputable def tensorToChartQuotient : MonoidAlgebraTensor T hQ →+* _ ⧸ Ideal.span {(baseChangeChart T hQ hQ'T hToricFPairFlat hCN hRP hCR hFL).boundaryEquation} :=
  tensorLift T hQ ((Ideal.Quotient.mk _).comp (monoidAlgebraLift (baseChangeChart T hQ hQ'T hToricFPairFlat hCN hRP hCR hFL).χ))
    ((quotientToBaseChangeQuotient T hQ hQ'T hToricFPairFlat hCN hRP hCR hFL).comp T.O.ι) (fun q => by
      letI := algebraMonoidAlgebra T.T.toToricFPair; letI := ToricCompletedBaseChange.monoidAlgebraAlgebraOfHom.{u} (appendZeroSubmonoidHom hQ)
      simp only [RingHom.comp_apply]
      rw [monoidAlgebraLift_single, show chartMonomialHom T (Multiplicative.ofAdd q) = ⟨unitMonomial e (q : Fin r → ℤ), T.emem q q.2⟩ from rfl,
        T.echi q, quotientToBaseChangeQuotient_mk]
      congr 1
      show baseChangeToCompletion T.T.toToricFPair (appendZeroSubmonoidHom hQ) (appendZeroSubmonoidHom hQ T.T.α)
        (AddMonoidAlgebra.single (appendZeroSubmonoidHom hQ q) (1 : ULiftInt.{u}) ⊗ₜ[AddMonoidAlgebra ULiftInt.{u} Q] (1 : T.S)) = _
      rw [includeLeft_single_map_eq_includeRight_character]; rfl)

theorem tensorToChartQuotient_includeMonoidAlgebra (m : AddMonoidAlgebra ULiftInt.{u} Q') : tensorToChartQuotient T hQ hQ'T hToricFPairFlat hCN hRP hCR hFL (includeMonoidAlgebra T hQ m) =
    Ideal.Quotient.mk _ (monoidAlgebraLift (baseChangeChart T hQ hQ'T hToricFPairFlat hCN hRP hCR hFL).χ m) := tensorLift_includeMonoidAlgebra T hQ _ _ _ m

theorem tensorToChartQuotient_includeSubalgebra (a : A) : tensorToChartQuotient T hQ hQ'T hToricFPairFlat hCN hRP hCR hFL (includeSubalgebra T hQ a) =
    quotientToBaseChangeQuotient T hQ hQ'T hToricFPairFlat hCN hRP hCR hFL (T.O.ι a) := tensorLift_includeSubalgebra T hQ _ _ _ a

theorem tensorToChartQuotient_alphaMonomial : tensorToChartQuotient T hQ hQ'T hToricFPairFlat hCN hRP hCR hFL (alphaMonomial T hQ hα') =
    Ideal.Quotient.mk _ (baseChangeChart T hQ hQ'T hToricFPairFlat hCN hRP hCR hFL).uniformizerCharacter := by
  rw [alphaMonomial, tensorToChartQuotient_includeMonoidAlgebra, monoidAlgebraLift_single, ToricAdicChartPair.uniformizerCharacter]
  congr 2
  exact (appendZeroSubmonoidHom_uniformizerExponent T hQ hα').symm

theorem ker_toAdjoinMonomials_le (hK : ∀ x : MonoidAlgebraTensor T hQ, toExtensionField T hQ tt x = 0 → ∃ N : ℕ, alphaMonomial T hQ hα' ^ N * x = 0) :
    RingHom.ker (toAdjoinMonomials T hQ tt) ≤ RingHom.ker (tensorToChartQuotient T hQ hQ'T hToricFPairFlat hCN hRP hCR hFL) := by
  intro x hx
  rw [RingHom.mem_ker] at hx ⊢
  have hx' : toExtensionField T hQ tt x = 0 := congrArg Subtype.val hx
  obtain ⟨N, hN⟩ := hK x hx'
  have h1 : tensorToChartQuotient T hQ hQ'T hToricFPairFlat hCN hRP hCR hFL (alphaMonomial T hQ hα' ^ N * x) = 0 := by rw [hN, map_zero]
  rw [map_mul, map_pow, tensorToChartQuotient_alphaMonomial, ← map_pow] at h1
  exact eq_zero_of_uniformizerCharacter_pow_mul_eq_zero _ N _ h1

noncomputable def adjoinMonomialsToChartQuotient (hker : RingHom.ker (toAdjoinMonomials T hQ tt) ≤ RingHom.ker (tensorToChartQuotient T hQ hQ'T hToricFPairFlat hCN hRP hCR hFL)) :
    adjoinMonomials A Q' (appendUnits e tt) →+* _ ⧸ Ideal.span {(baseChangeChart T hQ hQ'T hToricFPairFlat hCN hRP hCR hFL).boundaryEquation} :=
  (Ideal.Quotient.lift _ (tensorToChartQuotient T hQ hQ'T hToricFPairFlat hCN hRP hCR hFL) (fun _ hx => hker hx)).comp
    (RingHom.quotientKerEquivOfSurjective (toAdjoinMonomials_surjective T hQ tt)).symm.toRingHom

theorem adjoinMonomialsToChartQuotient_toAdjoinMonomials (hker : RingHom.ker (toAdjoinMonomials T hQ tt) ≤ RingHom.ker (tensorToChartQuotient T hQ hQ'T hToricFPairFlat hCN hRP hCR hFL)) (x : MonoidAlgebraTensor T hQ) :
    adjoinMonomialsToChartQuotient T hQ hQ'T tt hToricFPairFlat hCN hRP hCR hFL hker (toAdjoinMonomials T hQ tt x) = tensorToChartQuotient T hQ hQ'T hToricFPairFlat hCN hRP hCR hFL x := by
  have h : (RingHom.quotientKerEquivOfSurjective (toAdjoinMonomials_surjective T hQ tt)).symm (toAdjoinMonomials T hQ tt x) = Ideal.Quotient.mk _ x := by
    rw [RingEquiv.symm_apply_eq, RingHom.quotientKerEquivOfSurjective_apply_mk]
  show Ideal.Quotient.lift _ (tensorToChartQuotient T hQ hQ'T hToricFPairFlat hCN hRP hCR hFL)
    (fun _ hy => hker hy)
    ((RingHom.quotientKerEquivOfSurjective (toAdjoinMonomials_surjective T hQ tt)).symm (toAdjoinMonomials T hQ tt x)) = _
  rw [h]
  exact Ideal.Quotient.lift_mk _ _ _

end
end MonomialBaseChange
end Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts
