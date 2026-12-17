import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.HeightOneLocalization
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.HeightOneIntersection
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.KrullDomainAndTubeDefs
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
namespace Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions IsLocalRing
universe u

namespace ValuativeTest
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]

theorem mem_iff_forall_isRankOneValuation (hO : ChartAlgebraHypotheses vk) {R : Subalgebra vk.integer K} {x : K} (hR : IsPoint R) :
    x ∈ R ↔ ∀ ξ ∈ spec R, IsRankOneValuation ξ → x ∈ ξ := by
  refine ⟨fun hx ξ hξ _ => LocalSubalgebras.le_of_mem_spec hξ hx, fun h => hO.ht1Inter hR fun P hP h1 => ?_⟩
  have h0 : P ≠ ⊥ := by
    rintro rfl
    rw [Ideal.height_bot] at h1
    exact zero_ne_one h1
  exact h (localizationAt R P) ⟨P, hP, rfl⟩ (isRankOneValuation_localizationAt_of_height_le_one hO hR P h1.le h0)

theorem eq_of_isRankOneValuation_of_le {ξ ξ' : Subalgebra vk.integer K} (hD : IsRankOneValuation ξ) (hle : ξ ≤ ξ') {f : K} (hf0 : f ≠ 0)
    (hu : ¬ IsUnitIn ξ' f) : ξ' = ξ := by
  have hval : IsValuationSubalgebra ξ' := fun x => (hD.1 x).imp (fun h => hle h) (fun h => hle h)
  rcases hD.2.2 _ hval hle with e | e
  · exact e
  · exact absurd ⟨by rw [e]; exact Algebra.mem_top, hf0, by rw [e]; exact Algebra.mem_top⟩ hu

theorem finite_isRankOneValuation_not_isUnitIn (hO : ChartAlgebraHypotheses vk) {A : Subalgebra vk.integer K} {f : K} (hA : IsAffineChart A) (hf : f ∈ A) (hf0 : f ≠ 0) :
    {ξ | ξ ∈ spec A ∧ IsRankOneValuation ξ ∧ ¬ IsUnitIn ξ f}.Finite := by
  obtain ⟨f', rfl⟩ : ∃ f' : A, (f' : K) = f := ⟨⟨f, hf⟩, rfl⟩
  refine ((hO.minimalPrimes_finite hA f').image (localizationAt A)).subset ?_
  rintro ξ ⟨⟨P, hP, rfl⟩, hD, hu⟩
  refine ⟨P, ?_, rfl⟩
  have hfP : f' ∈ P := (LocalSubalgebras.mem_iff_not_isUnitIn_localizationAt hP _).2 hu
  refine ⟨⟨hP, by rw [Ideal.span_le, Set.singleton_subset_iff]; exact hfP⟩, fun Q hQ hQP => ?_⟩
  have hspec : localizationAt A Q ∈ spec (localizationAt A P) := LocalSubalgebras.mem_spec_of_le_of_le ⟨Q, hQ.1, rfl⟩ (le_localizationAt A P) (localizationAt_le_of_le hQ.1 hQP)
  have hfQ : f' ∈ Q := hQ.2 (Ideal.mem_span_singleton_self _)
  have e := eq_of_isRankOneValuation_of_le hD (LocalSubalgebras.le_of_mem_spec hspec) hf0 ((LocalSubalgebras.mem_iff_not_isUnitIn_localizationAt hQ.1 _).1 hfQ)
  intro a ha
  have h1 := (LocalSubalgebras.mem_iff_not_isUnitIn_localizationAt hP a).1 ha
  rw [← e] at h1
  exact (LocalSubalgebras.mem_iff_not_isUnitIn_localizationAt hQ.1 a).2 h1

theorem isRankOneValuation_iff_minimal_not_isUnitIn (hO : ChartAlgebraHypotheses vk) {R ξ : Subalgebra vk.integer K} {f : K} (hR : IsPoint R) (hf : f ∈ R) (hf0 : f ≠ 0)
    (hξ : ξ ∈ spec R) (hu : ¬ IsUnitIn ξ f) :
    IsRankOneValuation ξ ↔ ∀ ξ' ∈ spec ξ, ¬ IsUnitIn ξ' f → ξ' = ξ := by
  obtain ⟨P, hP, rfl⟩ := hξ
  obtain ⟨f', rfl⟩ : ∃ f' : R, (f' : K) = f := ⟨⟨f, hf⟩, rfl⟩
  constructor
  · rintro hD ξ' hξ' hu'
    exact eq_of_isRankOneValuation_of_le hD (LocalSubalgebras.le_of_mem_spec hξ') hf0 hu'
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

theorem exists_isRankOneValuation_not_isUnitIn (hO : ChartAlgebraHypotheses vk) {R : Subalgebra vk.integer K} {f : K} (hR : IsPoint R) (hf : f ∈ nonunitsIn R) (hf0 : f ≠ 0) :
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

theorem isValuationSubalgebra_of_isRankOneValuation {ξ : Subalgebra vk.integer K} (_hF : IsFractionSubalgebra ξ) (hD : IsRankOneValuation ξ) : IsValuationSubalgebra ξ := hD.1

end ValuativeTest

theorem krullDomainProperty (k : Type u) [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] (hB : SpecLocalizationProperties vk) (hO : ChartAlgebraHypotheses vk) :
    KrullDomainProperty vk where
  mem := fun hR => ValuativeTest.mem_iff_forall_isRankOneValuation hO hR
  fin := fun hA hf hf0 => ValuativeTest.finite_isRankOneValuation_not_isUnitIn hO hA hf hf0
  minimal := fun hR hf hf0 hξ hu => ValuativeTest.isRankOneValuation_iff_minimal_not_isUnitIn hO hR hf hf0 hξ hu
  ex := fun hR hf hf0 => ValuativeTest.exists_isRankOneValuation_not_isUnitIn hO hR hf hf0
  val := fun hF hD => ValuativeTest.isValuationSubalgebra_of_isRankOneValuation hF hD

end Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra
