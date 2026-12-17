import Desingularization.SemistableReduction.ResidueCharP.IsometricEmbeddings.LeadingTermsMatch
import Desingularization.SemistableReduction.ResidueCharP.IsometricEmbeddings.RestrictedSeries
import Desingularization.SemistableReduction.ResidueCharP.IsometricEmbeddings.CoefficientCalculus
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.LevelIdeals.IsometricHahnEmbedding
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords

open Desingularization.SemistableReduction.LevelIdeals.IsometricHahnEmbedding.LeadingTerms Desingularization.SemistableReduction.LevelIdeals.TeichmullerExpansion.TeichmullerSeries.MatchedPairs in
theorem matchedEmbeddingExtendsSubring_of_restrictedSeriesIsSubfield (hRestrictedSeriesSubfield : RestrictedSeriesIsSubfield.{u}) (hO : SphericallyCompleteAndAlgClosed.{u}) (hU : IsUltrametric.{u}) (h01 : ZeroAndOneEqSingle.{u}) (hAL : CoeffAddOfCoeffEqZeroBelow.{u}) (hOrdAndLeadingCoeffOfMulAndAdd : OrdAndLeadingCoeffOfMulAndAdd.{u})
    (hlt : NormCoefficientProperties.NormLtExpNegIff.{u}) : MatchedEmbeddingExtendsSubring.{u} := by
  intro kF κ _ _ D _ s ι G A hdiv hval hA hιA 𝒢₀ h𝒢₀
  obtain ⟨S, hS⟩ := hRestrictedSeriesSubfield κ G A
  obtain ⟨-, hopen, hac⟩ := hO κ G A S hdiv hA hS
  have hUl : IsUltrametricDist (RealHahnSeriesField κ) := hU κ
  have hUS : IsUltrametricDist S :=
    ⟨fun x y z => IsUltrametricDist.dist_triangle_max (x : RealHahnSeriesField κ) y z⟩
  have h0 : (0 : RealHahnSeriesField κ) = zeroSeries := (h01 κ).1
  have hmemS : ∀ y : RealHahnSeriesField κ, y ∈ S ↔ y ∈ restrictedSeries G A.toSubring := fun y => by
    rw [← hS]; rfl
  let M : D.F → S → Prop := fun x y => LeadingTermsMatch D s ι x (y : RealHahnSeriesField κ)
  have hValMatching : IsValuationMatching D.v M :=
    { zero := Or.inl ⟨rfl, rfl⟩
      one := (h𝒢₀ 1 𝒢₀.one_mem).1
      negone := (h𝒢₀ (-1) (𝒢₀.neg_mem 𝒢₀.one_mem)).1
      norm := fun x y hm => nnnorm_eq_valuation_of_leadingTermsMatch D s ι hm
      mul := fun x y x' y' hm hm' => leadingTermsMatch_mul D s ι (fun y y' hy hy' =>
        ⟨(hOrdAndLeadingCoeffOfMulAndAdd κ y y' hy hy').1, (hOrdAndLeadingCoeffOfMulAndAdd κ y y' hy hy').2.1, (hOrdAndLeadingCoeffOfMulAndAdd κ y y' hy hy').2.2.1⟩) hm hm'
      add := fun r x y x' y' h1 h2 => agreeAtLevel_add D s ι h0 (hlt κ) (hAL κ) r x y x' y' h1 h2
      ex := fun x => by
        obtain ⟨y, hy, hm⟩ := exists_mem_restrictedSeries_leadingTermsMatch D s ι h0 G A hval hιA x
        exact ⟨⟨y, (hmemS y).2 hy⟩, hm⟩ }
  obtain ⟨j, hj, hj0⟩ := exists_ringHom_matched_extending hopen hValMatching
    (𝒢₀.comap (RingHom.prodMap (RingHom.id D.F) S.subtype)) (fun q hq => (h𝒢₀ _ hq).1)
  refine ⟨S.subtype.comp j, fun x => ⟨hj x, (hmemS _).1 (j x).2⟩, fun q hq => ?_⟩
  have h2 : q.2 ∈ S := (hmemS _).2 (h𝒢₀ q hq).2
  have := hj0 (q.1, ⟨q.2, h2⟩) hq
  exact congrArg Subtype.val this

theorem matchedEmbeddingExtendsSubring : MatchedEmbeddingExtendsSubring.{u} :=
  matchedEmbeddingExtendsSubring_of_restrictedSeriesIsSubfield restrictedSeriesIsSubfield sphericallyCompleteAndAlgClosed isUltrametric zeroAndOneEqSingle coeffAddOfCoeffEqZeroBelow ordAndLeadingCoeffOfMulAndAdd
    NormCoefficientProperties.normLtExpNegIff

end Desingularization.SemistableReduction.LevelIdeals.IsometricHahnEmbedding
