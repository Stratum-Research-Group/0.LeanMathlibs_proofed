import Desingularization.SemistableReduction.ResidueCharP.DiscreteSubfields.NoetherianDiscreteBase.KrullPropertiesAtPoints
import Desingularization.SemistableReduction.ResidueCharP.DiscreteSubfields.NoetherianDiscreteBase.ComplementOfOpenZeroLocus
import Desingularization.SemistableReduction.ResidueCharP.DiscreteSubfields.NoetherianDiscreteBase.CoefficientSpanFiniteness
import Desingularization.SemistableReduction.ResidueCharP.DiscreteSubfields.DiscreteSubfieldLevels
import Desingularization.SemistableReduction.ResidueCharP.DiscreteSubfields.NoetherianDiscreteBase.DiscreteBaseNoetherian
import Desingularization.SemistableReduction.ResidueCharP.DiscreteSubfields.NoetherianDiscreteBase.FiniteNormalizationOfForm
import Desingularization.SemistableReduction.LevelModels.SpreadingOut.RankOneValuationsAndDescent.ChartMinimalPrimes
noncomputable section
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.LevelIdeals

namespace RankOneValuations
open Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.ValuativeTest Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions IsLocalRing Submodule

structure KrullDimensionHypotheses {k : Type u} [Field k] (vk : Valuation k NNReal) [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] : Prop where
  kr : LocalizationHeightLeOneIsRankOne vk
  minimalPrimesFinite : ChartMinimalPrimesSpanFinite vk
  pit : PrincipalIdealTheoremAtPoint vk
  ht1Inter : PointEqInterHeightOneLocalizations vk

variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]

theorem isRankOneValuation_localizationAt_of_height_le_one (hO : KrullDimensionHypotheses vk) {R : Subalgebra vk.integer K} (hR : IsPoint R) (P : Ideal R) [hP : P.IsPrime]
    (hh : P.height ≤ 1) (h0 : P ≠ ⊥) : IsRankOneValuation (localizationAt R P) :=
  hO.kr hR P hh h0

theorem mem_iff_forall_isRankOneValuation_mem (hO : KrullDimensionHypotheses vk) {R : Subalgebra vk.integer K} {x : K} (hR : IsPoint R) :
    x ∈ R ↔ ∀ ξ ∈ spec R, IsRankOneValuation ξ → x ∈ ξ := by
  refine ⟨fun hx ξ hξ _ => LocalSubalgebras.le_of_mem_spec hξ hx, fun h => hO.ht1Inter hR fun P hP h1 => ?_⟩
  have h0 : P ≠ ⊥ := by
    rintro rfl
    rw [Ideal.height_bot] at h1
    exact zero_ne_one h1
  exact h (localizationAt R P) ⟨P, hP, rfl⟩ (isRankOneValuation_localizationAt_of_height_le_one hO hR P h1.le h0)

theorem eq_of_isRankOneValuation_of_le_of_not_isUnitIn {ξ ξ' : Subalgebra vk.integer K} (hD : IsRankOneValuation ξ) (hle : ξ ≤ ξ') {f : K} (hf0 : f ≠ 0)
    (hu : ¬ IsUnitIn ξ' f) : ξ' = ξ := by
  have hval : IsValuationSubalgebra ξ' := fun x => (hD.1 x).imp (fun h => hle h) (fun h => hle h)
  rcases hD.2.2 _ hval hle with e | e
  · exact e
  · exact absurd ⟨by rw [e]; exact Algebra.mem_top, hf0, by rw [e]; exact Algebra.mem_top⟩ hu

theorem finite_setOf_isRankOneValuation_not_isUnitIn (hO : KrullDimensionHypotheses vk) {A : Subalgebra vk.integer K} {f : K} (hA : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsAffineChart A) (hf : f ∈ A) (hf0 : f ≠ 0) :
    {ξ | ξ ∈ spec A ∧ IsRankOneValuation ξ ∧ ¬ IsUnitIn ξ f}.Finite := by
  obtain ⟨f', rfl⟩ : ∃ f' : A, (f' : K) = f := ⟨⟨f, hf⟩, rfl⟩
  refine ((hO.minimalPrimesFinite hA f').image (localizationAt A)).subset ?_
  rintro ξ ⟨⟨P, hP, rfl⟩, hD, hu⟩
  refine ⟨P, ?_, rfl⟩
  have hfP : f' ∈ P := (LocalSubalgebras.mem_iff_not_isUnitIn_localizationAt hP _).2 hu
  refine ⟨⟨hP, by rw [Ideal.span_le, Set.singleton_subset_iff]; exact hfP⟩, fun Q hQ hQP => ?_⟩
  have hspec : localizationAt A Q ∈ spec (localizationAt A P) := LocalSubalgebras.mem_spec_of_le_of_le ⟨Q, hQ.1, rfl⟩ (le_localizationAt A P) (localizationAt_le_of_le hQ.1 hQP)
  have hfQ : f' ∈ Q := hQ.2 (Ideal.mem_span_singleton_self _)
  have e := eq_of_isRankOneValuation_of_le_of_not_isUnitIn hD (LocalSubalgebras.le_of_mem_spec hspec) hf0 ((LocalSubalgebras.mem_iff_not_isUnitIn_localizationAt hQ.1 _).1 hfQ)
  intro a ha
  have h1 := (LocalSubalgebras.mem_iff_not_isUnitIn_localizationAt hP a).1 ha
  rw [← e] at h1
  exact (LocalSubalgebras.mem_iff_not_isUnitIn_localizationAt hQ.1 a).2 h1

theorem isRankOneValuation_iff_minimal_not_isUnitIn (hO : KrullDimensionHypotheses vk) {R ξ : Subalgebra vk.integer K} {f : K} (hR : IsPoint R) (hf : f ∈ R) (hf0 : f ≠ 0)
    (hξ : ξ ∈ spec R) (hu : ¬ IsUnitIn ξ f) :
    IsRankOneValuation ξ ↔ ∀ ξ' ∈ spec ξ, ¬ IsUnitIn ξ' f → ξ' = ξ := by
  obtain ⟨P, hP, rfl⟩ := hξ
  obtain ⟨f', rfl⟩ : ∃ f' : R, (f' : K) = f := ⟨⟨f, hf⟩, rfl⟩
  constructor
  · rintro hD ξ' hξ' hu'
    exact eq_of_isRankOneValuation_of_le_of_not_isUnitIn hD (LocalSubalgebras.le_of_mem_spec hξ') hf0 hu'
  · intro h
    have hfP : f' ∈ P := (LocalSubalgebras.mem_iff_not_isUnitIn_localizationAt hP _).2 hu
    have hmin : P ∈ (Ideal.span {f'}).minimalPrimes := by
      refine ⟨⟨hP, by rw [Ideal.span_le, Set.singleton_subset_iff]; exact hfP⟩, fun Q hQ hQP => ?_⟩
      have hspec : localizationAt R Q ∈ spec (localizationAt R P) :=
        LocalSubalgebras.mem_spec_of_le_of_le ⟨Q, hQ.1, rfl⟩ (le_localizationAt R P) (localizationAt_le_of_le hQ.1 hQP)
      have hfQ : f' ∈ Q := hQ.2 (Ideal.mem_span_singleton_self _)
      have e := h _ hspec ((LocalSubalgebras.mem_iff_not_isUnitIn_localizationAt hQ.1 _).1 hfQ)
      intro a ha
      have h1 := (LocalSubalgebras.mem_iff_not_isUnitIn_localizationAt hP a).1 ha
      rw [← e] at h1
      exact (LocalSubalgebras.mem_iff_not_isUnitIn_localizationAt hQ.1 a).2 h1
    have hf0' : f' ≠ 0 := fun e => hf0 (congrArg Subtype.val e)
    exact isRankOneValuation_localizationAt_of_height_le_one hO hR P (hO.pit hR f' hf0' P hmin)
      (fun e => hf0 (by rw [e, Ideal.mem_bot] at hfP; exact congrArg Subtype.val hfP))

theorem exists_isRankOneValuation_not_isUnitIn (hO : KrullDimensionHypotheses vk) {R : Subalgebra vk.integer K} {f : K} (hR : IsPoint R) (hf : f ∈ nonunitsIn R) (hf0 : f ≠ 0) :
    ∃ ξ ∈ spec R, IsRankOneValuation ξ ∧ ¬ IsUnitIn ξ f := by
  obtain ⟨f', rfl⟩ : ∃ f' : R, (f' : K) = f := ⟨⟨f, hf.1⟩, rfl⟩
  have hne : Ideal.span {f'} ≠ ⊤ := by
    rw [Ne, Ideal.span_singleton_eq_top]
    exact fun h => hf.2 ((LocalSubalgebras.isUnitIn_coe_iff_isUnit f').2 h)
  obtain ⟨P, hP⟩ := Ideal.nonempty_minimalPrimes hne
  have hPp := hP.isPrime
  have hfP : f' ∈ P := hP.1.2 (Ideal.mem_span_singleton_self f')
  have hf0' : f' ≠ 0 := fun e => hf0 (congrArg Subtype.val e)
  exact ⟨localizationAt R P, ⟨P, hPp, rfl⟩,
    isRankOneValuation_localizationAt_of_height_le_one hO hR P (hO.pit hR f' hf0' P hP)
      (fun e => hf0 (by rw [e, Ideal.mem_bot] at hfP; exact congrArg Subtype.val hfP)),
    (LocalSubalgebras.mem_iff_not_isUnitIn_localizationAt hPp f').1 hfP⟩

theorem krullDomainProperty_of_krullDimensionHypotheses (hO : KrullDimensionHypotheses vk) : KrullDomainProperty vk where
  mem := fun hR => mem_iff_forall_isRankOneValuation_mem hO hR
  fin := fun hA hf hf0 => finite_setOf_isRankOneValuation_not_isUnitIn hO hA hf hf0
  minimal := fun hR hf hf0 hξ hu => isRankOneValuation_iff_minimal_not_isUnitIn hO hR hf hf0 hξ hu
  ex := fun hR hf hf0 => exists_isRankOneValuation_not_isUnitIn hO hR hf hf0
  val := fun hF hD => ValuativeTest.isValuationSubalgebra_of_isRankOneValuation hF hD

end RankOneValuations

section
variable {k : Type u} [Field k] {vk : Valuation k ℝ≥0} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk]

theorem specLocalization_of_isDiscreteBase (hD : IsDiscreteBase vk) : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.SpecLocalizationProperties vk := Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.specLocalizationProperties_of_isCoherentAtChartsAndPoints k (isCoherentAtChartsAndPoints_of_isDiscreteBase hD)
theorem grading_of_isDiscreteBase (hD : IsDiscreteBase vk) : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.GradedSubalgebraProperties vk := Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.gradedSubalgebraProperties_of_specLocalizationProperties vk (specLocalization_of_isDiscreteBase hD)
theorem varietyProperties_of_isDiscreteBase (hD : IsDiscreteBase vk) : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.VarietyProperties vk := Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.varietyProperties vk (specLocalization_of_isDiscreteBase hD) (grading_of_isDiscreteBase hD)
theorem idealSheafProperties_of_isDiscreteBase (hD : IsDiscreteBase vk) : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IdealSheafProperties vk := Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.idealSheafProperties_of_axioms (specLocalization_of_isDiscreteBase hD) (grading_of_isDiscreteBase hD) (varietyProperties_of_isDiscreteBase hD) (complementOfOpenIsZeroLocus_of_isDiscreteBase hD)
theorem krullDomainProperty_of_isDiscreteBase (hD : IsDiscreteBase vk) : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.KrullDomainProperty vk :=
  RankOneValuations.krullDomainProperty_of_krullDimensionHypotheses ⟨DiscreteBaseLocalization.localizationHeightLeOneIsRankOne_of_isDiscreteBase hD, Desingularization.SemistableReduction.LevelSubrings.chartMinimalPrimesSpanFinite_of_discretelyValuedBaseSubfield vk, DiscreteBaseLocalization.principalIdealTheoremAtPoint_of_isDiscreteBase hD, DiscreteBaseLocalization.pointEqInterHeightOneLocalizations_of_isDiscreteBase hD⟩
theorem extendByClosureProperties_of_isDiscreteBase (hD : IsDiscreteBase vk) : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.ExtendByClosureProperties vk :=
  Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.extendByClosureProperties_of_closeUpSpanFG vk (specLocalization_of_isDiscreteBase hD) (grading_of_isDiscreteBase hD) (varietyProperties_of_isDiscreteBase hD) (closeUpSpanFG_of_isDiscreteBase hD)

end

end Desingularization.SemistableReduction.LevelIdeals
