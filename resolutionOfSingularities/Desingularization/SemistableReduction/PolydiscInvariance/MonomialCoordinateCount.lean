import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.PolydiscInvariance.ImageRingCoordinates
import Desingularization.SemistableReduction.AbhyankarInequality.HenselianValuationTheorems
import Desingularization.SemistableReduction.ChartsOfValuations.GaussExtensionResidueClosure
import Desingularization.SemistableReduction.ChartsOfValuations.RankTrdegHenselization
open scoped NNReal
namespace Desingularization.SemistableReduction.CubeTranslations.ImageChart
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.LocalMonomialization Desingularization.SemistableReduction.FormalFlows Desingularization.HenselianFunctions MvPolynomial
universe u

variable {k K Ω : Type u} [Field k] [Field K] [Algebra k K] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
  {η : Desingularization.LogRegularModels.SeminormPoint k K} {P : K →ₐ[k] Ω} {L : IntermediateField k Ω} (C : LogCoordinateSystem η)

theorem essFiniteType_imageField (hL : IsImageField P L) (hK : Algebra.EssFiniteType k K) : Algebra.EssFiniteType k L :=
  (Algebra.EssFiniteType.iff_of_algEquiv
    (P.equivFieldRange.trans (IntermediateField.equivOfEq (PullbackChart.eq_fieldRange hL).symm))).1 hK

theorem multiplicativelyIndependentValues_pow {m : ℕ} {y : Fin m → Ω} (hy : Desingularization.MultiplicativelyIndependentValues (normValuation Ω) y) (n : Fin m → ℕ) (hn : ∀ i, 0 < n i) :
    Desingularization.MultiplicativelyIndependentValues (normValuation Ω) (fun i => y i ^ n i) := by
  refine ⟨fun i => pow_ne_zero _ (hy.1 i), fun b hb => ?_⟩
  have h0 : (fun i => (n i : ℤ) * b i) = 0 := by
    apply hy.2
    rw [← hb]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [map_pow, ← zpow_natCast, ← zpow_mul]
  funext i
  have hi := congrFun h0 i
  simp only [Pi.zero_apply, mul_eq_zero] at hi
  rcases hi with h | h
  · have := hn i
    omega
  · exact h

theorem numMonomialCoords_eq_rationalRank [Desingularization.PerfectBaseField k] [IsAlgClosed Ω] (hP : IsIsometricEmbedding η P) (hL : IsImageField P L) (hK : Algebra.EssFiniteType k K)
    (hC : C.IsChart) : C.r = Desingularization.rationalRank (Desingularization.restrict (normValuation Ω) L) := by
  have hw := PullbackChart.isTrivialOnBase_normValuation hP
  have hA := ImmediateExtensions.HenselizationPropositions.abhyankarInequality (k := k) hw
  apply le_antisymm
  · exact LocalMonomialization.le_ratRank_of_valIndep hw hA (essFiniteType_imageField hL hK) (fun i => (hL _).2 ⟨_, rfl⟩) (multiplicativelyIndependentValues_monomialCoord C hP hC)
  · apply csSup_le'
    rintro m ⟨y, hy⟩
    have hy' := (LocalMonomialization.valIndep_restr y).1 hy
    choose g hg using fun i => (hL _).1 (y i).2
    have hg0 : ∀ i, g i ≠ 0 := fun i h => hy'.1 i (by show ((y i : L) : Ω) = 0; rw [← hg i, h, map_zero])
    choose n a hn ha using fun i => hC.2.1 (g i) (hg0 i)
    refine Charts.TranscendenceDegreeBounds.card_le_of_valuation_eq_prod_zpow (multiplicativelyIndependentValues_pow hy' n hn) (x := fun j => P (C.x j))
      (fun j => (multiplicativelyIndependentValues_monomialCoord C hP hC).1 j) a fun i => ?_
    rw [← NNReal.coe_inj]
    have := ha i
    simpa [← hg i, NNReal.coe_prod, NNReal.coe_zpow, PullbackChart.normValuation_apply, hP.2, map_pow] using this
end Desingularization.SemistableReduction.CubeTranslations.ImageChart
