import Desingularization.SemistableReduction.ResidueCharP.WittHahnSeries.MatchedPairs

open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.LevelIdeals.TeichmullerExpansion
namespace TeichmullerSeries

open Desingularization.SemistableReduction.LevelIdeals.TeichmullerExpansion.TeichmullerSeries.MatchedPairs in
theorem existsEmbeddingExtendingMatchedSubring_of_series_properties (hExistsSubfieldCoeffSupportSet : ExistsSubfieldCoeffSupportSet.{u}) (hO : SubfieldIsAlgClosedSphericallyComplete.{u}) (hU : IsUltrametricDistOfField.{u}) (h01 : ZeroAndOneEqSingle.{u}) (hAL : CoeffAddOfCoeffZeroBelow.{u}) (hOrderLeadingCoeffMulAdd : OrderLeadingCoeffMulAddOfIsDomain.{u})
    (hlt : TeichmullerNormProperties.NormLtExpIff.{u}) : ExistsEmbeddingExtendingMatchedSubring.{u} := by
  intro p _ e he kF κ _ _ _ _ _ D _ s ι G A heG hdiv hval hA hιA 𝒢₀ h𝒢₀
  have hperf : ∀ a ∈ A, ∃ b ∈ A, b ^ p = a := by
    intro a ha
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (⟨a, ha⟩ : A) (Fact.out : p.Prime).pos
    exact ⟨z, z.2, congrArg Subtype.val hz⟩
  obtain ⟨S, hS⟩ := hExistsSubfieldCoeffSupportSet p e he κ G A heG hperf
  obtain ⟨-, hopen, hac⟩ := hO p e he κ G A S heG hdiv hA hS
  have hUl : IsUltrametricDist (TeichmullerSeries p e κ) := hU p e he κ
  have hUS : IsUltrametricDist S :=
    ⟨fun x y z => IsUltrametricDist.dist_triangle_max (x : TeichmullerSeries p e κ) y z⟩
  have h0 : (0 : TeichmullerSeries p e κ) = zeroSeries := (h01 p e he κ).1
  have hmemS : ∀ y : TeichmullerSeries p e κ, y ∈ S ↔ y ∈ coeffSupportSet G A.toSubring := fun y => by rw [← hS]; rfl
  let M : D.F → S → Prop := fun x y => IsMatchedPair D s ι x (y : TeichmullerSeries p e κ)
  have hValMatching : IsValuationMatching D.v M :=
    { zero := Or.inl ⟨rfl, rfl⟩
      one := (h𝒢₀ 1 𝒢₀.one_mem).1
      negone := (h𝒢₀ (-1) (𝒢₀.neg_mem 𝒢₀.one_mem)).1
      norm := fun x y hm => nnnorm_eq_valuation_of_isMatchedPair D s ι hm
      mul := fun x y x' y' hm hm' => isMatchedPair_mul D s ι (fun y y' hy hy' =>
        ⟨(hOrderLeadingCoeffMulAdd p e he κ y y' hy hy').1, (hOrderLeadingCoeffMulAdd p e he κ y y' hy hy').2.1,
          (hOrderLeadingCoeffMulAdd p e he κ y y' hy hy').2.2.1⟩) hm hm'
      add := fun r x y x' y' h1 h2 =>
        agreeAtLevel_add D s ι h0 (hlt p e he κ) (hAL p e he κ) r x y x' y' h1 h2
      ex := fun x => by
        obtain ⟨y, hy, hm⟩ := exists_isMatchedPair_mem_coeffSupportSet D s ι h0 G A hval hιA x
        exact ⟨⟨y, (hmemS y).2 hy⟩, hm⟩ }
  obtain ⟨j, hj, hj0⟩ := exists_ringHom_matched_extending hopen hValMatching
    (𝒢₀.comap (RingHom.prodMap (RingHom.id D.F) S.subtype)) (fun q hq => (h𝒢₀ _ hq).1)
  refine ⟨S.subtype.comp j, fun x => ⟨hj x, (hmemS _).1 (j x).2⟩, fun q hq => ?_⟩
  have h2 : q.2 ∈ S := (hmemS _).2 (h𝒢₀ q hq).2
  have := hj0 (q.1, ⟨q.2, h2⟩) hq
  exact congrArg Subtype.val this

end TeichmullerSeries
end Desingularization.SemistableReduction.LevelIdeals.TeichmullerExpansion
