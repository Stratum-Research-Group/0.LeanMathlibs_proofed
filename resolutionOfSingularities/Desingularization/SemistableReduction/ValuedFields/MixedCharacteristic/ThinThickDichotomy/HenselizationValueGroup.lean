import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierExtensions.AlgClosedHenselian
open IntermediateField Polynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.ThinThickDichotomy
open Desingularization.SemistableReduction.RegularModels.LocalUniformization Desingularization.SemistableReduction.RegularModels.ValuedFieldExtensions Desingularization.SemistableReduction.RegularModels.ValuedFieldExtensions.HenselizationCompletionIsometry

variable {k : Type u} [Field k] [CharZero k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}

theorem separable_of_integral {M : IntermediateField k Ω} {a : Ω} (ha : IsIntegral M a) : IsSeparable M a := by
  have : CharZero M := charZero_of_injective_algebraMap (algebraMap k M).injective
  exact (minpoly.irreducible ha).separable

theorem hasIsomorphicValueGroup_henselization [IsAlgClosed Ω] (E : IntermediateField k Ω)
    (hE : henselization w E = (E : Set Ω)) : HasIsomorphicValueGroup w E := by
  by_cases htriv : ∀ c ∈ E, c ≠ 0 → w c = 1
  · exact isometry_of_trivial htriv
  push Not at htriv
  obtain ⟨c, hc, hc0, hc1⟩ := htriv
  obtain ⟨x0, hx0, h1⟩ : ∃ x0 ∈ E, 1 < w x0 := by
    rcases lt_or_gt_of_ne hc1 with h | h
    · refine ⟨c⁻¹, inv_mem hc, ?_⟩
      have hpos : 0 < w c := pos_iff_ne_zero.2 ((Valuation.ne_zero_iff w).2 hc0)
      rw [map_inv₀]
      exact (one_lt_inv₀ hpos).2 h
    · exact ⟨c, hc, h⟩
  intro a b hai hb
  have ha : IsSeparable E a := separable_of_integral hai
  have hbm : minpoly E b = minpoly E a :=
    (minpoly.eq_of_irreducible_of_monic (minpoly.irreducible hai) hb (minpoly.monic hai)).symm
  have hbs : IsSeparable E b := by
    rw [IsSeparable, hbm]
    exact ha
  have hma := minpoly_eq w E hE ha
  have hmb := minpoly_eq w E hE hbs
  rw [hbm] at hmb
  have hint : ∀ y : Ω, minpoly (henselizationField w E) (Desingularization.SemistableReduction.RegularModels.ValuedFieldExtensions.HenselizationCompletionIsometry.inclusion w y) = (minpoly E a).map (comparisonMap w E) →
      IsIntegral (henselizationField w E) (Desingularization.SemistableReduction.RegularModels.ValuedFieldExtensions.HenselizationCompletionIsometry.inclusion w y) := by
    intro y hy
    by_contra h
    rw [minpoly.eq_zero h] at hy
    exact ((minpoly.monic hai).map (comparisonMap w E)).ne_zero hy.symm
  exact (valuation_eq_of_minpoly_eq w E x0 hx0 h1 (hint a hma) (hint b hmb) (hma.trans hmb.symm)).symm

variable [IsAlgClosed Ω]

theorem isIso_of_isAlgClosedNontrivialCountableValued (hw : trivialValuation k Ω w) : HenselizationHasIsomorphicValueGroup k Ω w := by
  have := InfinitePerfectField.of_perfectField k
  exact fun F E hE => hasIsomorphicValueGroup_henselization E ((AlgebraicallyClosedValuedField.isHenselian_iff_exists_root hw F).2.2.2 E hE).2.1

theorem exists_root_of_isHenselian (hw : trivialValuation k Ω w) : HenselLemma k Ω w := by
  have := InfinitePerfectField.of_perfectField k
  exact hensel_lemma hw (AlgebraicallyClosedValuedField.isHenselian_iff_exists_root hw) (AlgebraicallyClosedValuedField.newtonPolygon_slopes hw) (isIso_of_isAlgClosedNontrivialCountableValued hw)

theorem isHenselian_of_finite (hw : trivialValuation k Ω w) : HenselizationOfFiniteExtension k Ω w := by
  have := InfinitePerfectField.of_perfectField k
  exact finiteDimensional_henselization_adjoin hw (AlgebraicallyClosedValuedField.isHenselian_iff_exists_root hw) (exists_root_of_isHenselian hw)

theorem exists_of_isAlgClosedNontrivialCountableValued (hw : trivialValuation k Ω w) : LocalUniformization.LocalUniformizationOfImmediate k Ω w := by
  have := InfinitePerfectField.of_perfectField k
  exact exists_unique_valuation_extension hw (AlgebraicallyClosedValuedField.isHenselian_iff_exists_root hw) (isIso_of_isAlgClosedNontrivialCountableValued hw) (AlgebraicallyClosedValuedField.ringEquiv_lift hw) (isHenselian_of_finite hw)

end Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.ThinThickDichotomy
