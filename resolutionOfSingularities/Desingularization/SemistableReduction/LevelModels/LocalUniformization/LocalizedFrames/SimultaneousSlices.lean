import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.LocalizedFrames.WallDetection
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
namespace Desingularization.SemistableReduction.TerminalPresentations.CubeTowers
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.ExistsSimultaneousSlices
universe u
variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k]

theorem existsSimultaneousSlices_of_cubeFamilyProperties (L : AlgebraicLemmas vk) (Fm : CubeFamilyProperties vk) (C : LogTaylorCalculus vk) : ExistsSimultaneousSlices vk := by
  intro A B i μ N M n a₀ b₀ Ξ₀ a b Ξ hc hM ha₀ hb₀ hΞ₀ hst
  have step : ∀ (a' b' : IdealSheaf vk A.K) (Ξ' : IdealSheaf vk B.K), A.IsStableIdeal a' → A.IsStableIdeal b' → B.IsStableIdeal Ξ' → ∃ X₁, B.IsStableIdeal X₁ ∧
      IsLogRefinement B.F Ξ' X₁ ∧ ∀ u ∈ B.F.tube B.variety, B.BoundsIdealAt Ξ' (wallProductIdeal A B i μ M a' b') u → IsPrincipalAtCenter B.F X₁ (wallProductIdeal A B i μ M a' b') u :=
    fun a' b' Ξ' ha hb hΞ => C.see.step B Ξ' _ hΞ
      (isStableIdeal_mul C (isStableIdeal_pullbackIdeal Fm hc ha) (isStableIdeal_mul C (isStableIdeal_pullbackIdeal Fm hc hb) (isStableIdeal_wallIdeal C Fm hc M ha hb)))
  have tq : ∀ (a' b' : IdealSheaf vk A.K) (X : IdealSheaf vk B.K), A.IsStableIdeal a' → A.IsStableIdeal b' → B.IsStableIdeal X → ∃ (X₃ : IdealSheaf vk B.K) (d : ℕ)
      (r : IdealSheaf vk A.K), B.IsStableIdeal X₃ ∧ A.IsStableIdeal r ∧ (∀ R'' ∈ normalizedBlowup B.variety X₃, ∃ R' ∈ normalizedBlowup B.variety X, Dominates R'' R') ∧
      (∀ R' ∈ normalizedBlowup B.variety X, IsPrincipalWithUnitRatio i A.variety μ M a' b' R' →
        integralClosureIdeal R' (pullback B.variety X₃ R') = integralClosureIdeal R' (idealMul (idealPow (pullback B.variety X) d) (torificIdeal i μ M) R') ∧
        (HasLogCoordinates B.boundaryIdeal R' → ∀ R'' ∈ normalizedBlowup B.variety X₃, Dominates R'' R' → HasLogCoordinates B.boundaryIdeal R'' ∧ HasLogCoordinates A.boundaryIdeal (R''.comap (i.restrictScalars vk.integer)))) ∧
      ∀ R' ∈ normalizedBlowup B.variety X₃, IsPrincipalWithUnitRatio i A.variety μ M a' b' R' → R'.comap (i.restrictScalars vk.integer) ∈ normalizedBlowup A.variety r ∧
        IsPrincipalAt (pullback A.variety a') (R'.comap (i.restrictScalars vk.integer)) ∧ IsPrincipalAt (pullback A.variety b') (R'.comap (i.restrictScalars vk.integer)) ∧
        R' ∈ normalizedBlowup B.variety (idealMul (pullbackIdeal i A.variety r) (levelIdeal i A.variety μ M a' b')) := by
    intro a' b' X ha hb hX
    obtain ⟨X₃, d, -, hs3, hup, htor⟩ := Fm.torify A B i μ N M a' b' X hc hM ha hb hX
    obtain ⟨r, hr, hq⟩ := Fm.quot A B i μ N M a' b' X₃ hc hM ha hb hs3
    exact ⟨X₃, d, r, hs3, hr, hup, htor, hq⟩
  obtain ⟨Y₁, s1₀, rf1₀, st1₀⟩ := step a₀ b₀ Ξ₀ ha₀ hb₀ hΞ₀
  choose X₁ s1 rf1 st1 using fun l => step (a l) (b l) (Ξ l) (hst l).1 (hst l).2.1 (hst l).2.2
  obtain ⟨Y₂, X₂, s2₀, rf2₀, h2⟩ := C.see.characterDegree B n Y₁ X₁ s1₀ s1
  obtain ⟨Y₃, d₀, r₀, s3₀, sr₀, up₀, tor₀, q₀⟩ := tq a₀ b₀ Y₂ ha₀ hb₀ s2₀
  choose X₃ d r s3 sr up tor q using fun l => tq (a l) (b l) (X₂ l) (hst l).1 (hst l).2.1 (h2 l).1
  have m0 : SliceModels A B i μ M a₀ b₀ Ξ₀ Y₁ Y₂ Y₃ d₀ r₀ :=
    ⟨ha₀, hb₀, hΞ₀, s1₀, s2₀, s3₀, sr₀, rf1₀, st1₀, rf2₀, up₀, tor₀, q₀⟩
  have ml : ∀ l, SliceModels A B i μ M (a l) (b l) (Ξ l) (X₁ l) (X₂ l) (X₃ l) (d l) (r l) := fun l =>
    ⟨(hst l).1, (hst l).2.1, (hst l).2.2, s1 l, (h2 l).1, s3 l, sr l, rf1 l, st1 l, (h2 l).2.1, up l, tor l, q l⟩
  refine ⟨r₀, r, isSlice_of_sliceModels L C Fm hc hM m0, fun l => ⟨isSlice_of_sliceModels L C Fm hc hM (ml l), fun u w ws0 wsl he =>
    equivalentAt_of_wallDetectedByIdeal L C Fm hc hM m0 (ml l) (fun u hu e => (h2 l).2.2 u hu e) ws0 wsl he⟩⟩
end Desingularization.SemistableReduction.TerminalPresentations.CubeTowers
