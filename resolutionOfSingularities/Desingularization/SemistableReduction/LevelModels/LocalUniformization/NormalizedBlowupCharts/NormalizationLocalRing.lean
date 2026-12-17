import Desingularization.SemistableReduction.LevelModels.LocalUniformization.NormalizedBlowupCharts.NormalizationAdjoinUnionHypotheses
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.Normalization
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.SpecLocalizationAxioms
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.NormalizationAdjoin
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.ChartFromBlowup
universe u

section
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]

theorem exists_mul_mem_of_mem_adjoin {P : K → Prop} (hP1 : P 1) (hPm : ∀ a b, P a → P b → P (a * b))
    {B' : Subalgebra vk.integer K} (hPB : ∀ a, P a → a ∈ B') {T : Set K}
    (hT : ∀ t ∈ T, ∃ H, P H ∧ H * t ∈ B') :
    ∀ c ∈ Algebra.adjoin vk.integer T, ∃ H, P H ∧ H * c ∈ B' := by
  intro c hc
  induction hc using Algebra.adjoin_induction with
  | mem x hx => exact hT x hx
  | algebraMap r => exact ⟨1, hP1, by rw [one_mul]; exact B'.algebraMap_mem r⟩
  | add x y _ _ hx hy =>
    obtain ⟨H, hP, hH⟩ := hx
    obtain ⟨H', hP', hH'⟩ := hy
    refine ⟨H * H', hPm _ _ hP hP', ?_⟩
    have : H * H' * (x + y) = H' * (H * x) + H * (H' * y) := by ring
    rw [this]
    exact B'.add_mem (B'.mul_mem (hPB _ hP') hH) (B'.mul_mem (hPB _ hP) hH')
  | mul x y _ _ hx hy =>
    obtain ⟨H, hP, hH⟩ := hx
    obtain ⟨H', hP', hH'⟩ := hy
    refine ⟨H * H', hPm _ _ hP hP', ?_⟩
    have : H * H' * (x * y) = (H * x) * (H' * y) := by ring
    rw [this]
    exact B'.mul_mem hH hH'

theorem normalization_le_of_isValuationSubalgebra (hB : ∀ {A : Subalgebra vk.integer K} {x : K},
    IsIntegral A x ↔ ∀ O, IsValuationSubalgebra O → A ≤ O → x ∈ O)
    {A O : Subalgebra vk.integer K} (hO : IsValuationSubalgebra O) (hAO : A ≤ O) : GlobalPrincipalization.normalization A ≤ O :=
  Algebra.adjoin_le fun _ hx => hB.1 hx O hO hAO

end

section
variable {k : Type u} [Field k] (vk : Valuation k NNReal) [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk]

theorem localRingOfNormalizationAdjoinUnion_of_specLocalization (hB : SpecLocalizationProperties vk) : LocalRingOfNormalizationAdjoinUnion vk := by
  intro K _ _ S₁ S₂ y R₂ hy hR
  set N₁ := GlobalPrincipalization.normalization (Algebra.adjoin vk.integer S₁) with hN₁
  set N := GlobalPrincipalization.normalization (Algebra.adjoin vk.integer (S₁ ∪ S₂)) with hN
  set B := Algebra.adjoin vk.integer ((y : Set K) ∪ S₂) with hBdef
  set B' := Algebra.adjoin vk.integer ((N₁ : Set K) ∪ S₂) with hB'def
  obtain ⟨-, hN₁y⟩ := hB.spec_iff.1 hy
  obtain ⟨hRL, hN₂R⟩ := hB.spec_iff.1 hR
  have hint : ∀ x, IsIntegral B' x → x ∈ N := by
    intro x hx
    refine mem_normalization_of_isIntegral (hB.normal_val.2 fun O hO hAO => ?_)
    have hB'O : B' ≤ O := by
      refine Algebra.adjoin_le (Set.union_subset ?_ ?_)
      · exact normalization_le_of_isValuationSubalgebra hB.normal_val hO
          ((Algebra.adjoin_mono Set.subset_union_left).trans hAO)
      · exact fun s hs => hAO (Algebra.subset_adjoin (Or.inr hs))
    exact hB.normal_val.1 hx O hO hB'O
  have hN₁N : N₁ ≤ N := normalization_mono (Algebra.adjoin_mono Set.subset_union_left)
  have hyR : y ≤ R₂ := fun z hz => hN₂R.1 (le_normalization _ (Algebra.subset_adjoin (Or.inl hz)))
  have hNN₂ : N ≤ GlobalPrincipalization.normalization B := by
    refine normalization_mono (Algebra.adjoin_le (Set.union_subset ?_ ?_))
    · exact fun s hs => Algebra.subset_adjoin (Or.inl (hN₁y.1 (le_normalization _ (Algebra.subset_adjoin hs))))
    · exact fun s hs => Algebra.subset_adjoin (Or.inr hs)
  have hden : ∀ z ∈ GlobalPrincipalization.normalization B, ∃ H, (H ∈ N₁ ∧ IsUnitIn y H) ∧ H * z ∈ N := by
    intro z hz
    obtain ⟨H, hP, hH⟩ := exists_isIntegral_mul_of_forall_exists_mul_mem (P := fun H => H ∈ N₁ ∧ IsUnitIn y H) (B := B) (B' := B')
      ⟨N₁.one_mem, isUnitIn_one y⟩ (fun a b ha hb => ⟨N₁.mul_mem ha.1 hb.1, isUnitIn_mul ha.2 hb.2⟩)
      (fun a ha => Algebra.subset_adjoin (Or.inl ha.1))
      (exists_mul_mem_of_mem_adjoin (P := fun H => H ∈ N₁ ∧ IsUnitIn y H) ⟨N₁.one_mem, isUnitIn_one y⟩
        (fun a b ha hb => ⟨N₁.mul_mem ha.1 hb.1, isUnitIn_mul ha.2 hb.2⟩)
        (fun a ha => Algebra.subset_adjoin (Or.inl ha.1)) (fun t ht => by
          rcases ht with ht | ht
          · obtain ⟨a, ha, b, hb, hbu, rfl⟩ := hN₁y.2 t ht
            refine ⟨b, ⟨hb, hbu⟩, ?_⟩
            rw [mul_div_cancel₀ a hbu.2.1]
            exact Algebra.subset_adjoin (Or.inl ha)
          · exact ⟨1, ⟨N₁.one_mem, isUnitIn_one y⟩, by
              rw [one_mul]; exact Algebra.subset_adjoin (Or.inr ht)⟩))
      (isIntegral_of_mem_normalization hz)
    exact ⟨H, hP, hint _ hH⟩
  refine hB.spec_iff.2 ⟨hRL, ?_, ?_⟩
  · exact hNN₂.trans hN₂R.1
  · intro x hx
    obtain ⟨a, ha, b, hb, hbu, rfl⟩ := hN₂R.2 x hx
    obtain ⟨H, ⟨hH₁, hHu⟩, hHa⟩ := hden a ha
    obtain ⟨H', ⟨hH₁', hHu'⟩, hHb⟩ := hden b hb
    refine ⟨H' * (H * a), N.mul_mem (hN₁N hH₁') hHa, H * (H' * b),
      N.mul_mem (hN₁N hH₁) hHb,
      isUnitIn_mul (isUnitIn_mono hyR hHu) (isUnitIn_mul (isUnitIn_mono hyR hHu') hbu), ?_⟩
    have h1 : H ≠ 0 := hHu.2.1
    have h2 : H' ≠ 0 := hHu'.2.1
    have h3 : b ≠ 0 := hbu.2.1
    field_simp

end
end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.NormalizationAdjoin
