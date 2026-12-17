import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FFiniteCharPos
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LocalizedFrames.TorificIdealPullback
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.ExistsSimultaneousSlices
universe u
variable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem existsSimultaneousSlices_of_orderCalculus (L : CommutativeAlgebraHypotheses k) (Fm : FamilyProperties k) (C : OrderCalculus k) : ExistsSimultaneousSlices k := by
  intro A B i μ N M n a₀ b₀ Ξ₀ a b Ξ hc hM ha₀ hb₀ hΞ₀ hst
  have step : ∀ (a' b' : IdealSheaf k A.K) (Ξ' : IdealSheaf k B.K), A.IsStable a' → A.IsStable b' → B.IsStable Ξ' → ∃ X₁, B.IsStable X₁ ∧
      IsLogRefinement B.F Ξ' X₁ ∧ ∀ u ∈ B.F.tube B.space, B.IsDominatedAt Ξ' (wallProductIdeal A B i μ M a' b') u → IsPrincipalAtCenter B.F X₁ (wallProductIdeal A B i μ M a' b') u :=
    fun a' b' Ξ' ha hb hΞ => C.see.step B Ξ' _ hΞ
      (isStable_mulIdeal C (isStable_pullbackIdeal Fm hc ha) (isStable_mulIdeal C (isStable_pullbackIdeal Fm hc hb) (isStable_wallIdeal C Fm hc M ha hb)))
  have tq : ∀ (a' b' : IdealSheaf k A.K) (X : IdealSheaf k B.K), A.IsStable a' → A.IsStable b' → B.IsStable X → ∃ (X₃ : IdealSheaf k B.K) (d : ℕ)
      (r : IdealSheaf k A.K), B.IsStable X₃ ∧ A.IsStable r ∧ (∀ R'' ∈ normalizedBlowup B.space X₃, ∃ R' ∈ normalizedBlowup B.space X, Dominates R'' R') ∧
      (∀ R' ∈ normalizedBlowup B.space X, IsOnWall i A.space μ M a' b' R' →
        integralClosureIdeal R' (pullback B.space X₃ R') = integralClosureIdeal R' (mulIdeal (powIdeal (pullback B.space X) d) (torificIdeal i μ M) R') ∧
        (IsLogRegular B.boundaryIdeal R' → ∀ R'' ∈ normalizedBlowup B.space X₃, Dominates R'' R' → IsLogRegular B.boundaryIdeal R'' ∧ IsLogRegular A.boundaryIdeal (R''.comap i))) ∧
      ∀ R' ∈ normalizedBlowup B.space X₃, IsOnWall i A.space μ M a' b' R' → R'.comap i ∈ normalizedBlowup A.space r ∧
        IsPrincipalAt (pullback A.space a') (R'.comap i) ∧ IsPrincipalAt (pullback A.space b') (R'.comap i) ∧
        R' ∈ normalizedBlowup B.space (mulIdeal (pullbackIdeal i A.space r) (wallIdeal i A.space μ M a' b')) := by
    intro a' b' X ha hb hX
    obtain ⟨X₃, d, -, hs3, hup, htor⟩ := Fm.torify A B i μ N M a' b' X hc hM ha hb hX
    obtain ⟨r, hr, hq⟩ := Fm.quot A B i μ N M a' b' X₃ hc hM ha hb hs3
    exact ⟨X₃, d, r, hs3, hr, hup, htor, hq⟩
  obtain ⟨Y₁, s1₀, rf1₀, st1₀⟩ := step a₀ b₀ Ξ₀ ha₀ hb₀ hΞ₀
  choose X₁ s1 rf1 st1 using fun l => step (a l) (b l) (Ξ l) (hst l).1 (hst l).2.1 (hst l).2.2
  obtain ⟨Y₂, X₂, s2₀, rf2₀, h2⟩ := C.see.characterDegree B n Y₁ X₁ s1₀ s1
  obtain ⟨Y₃, d₀, r₀, s3₀, sr₀, up₀, tor₀, q₀⟩ := tq a₀ b₀ Y₂ ha₀ hb₀ s2₀
  choose X₃ d r s3 sr up tor q using fun l => tq (a l) (b l) (X₂ l) (hst l).1 (hst l).2.1 (h2 l).1
  have m0 : MemberModels A B i μ M a₀ b₀ Ξ₀ Y₁ Y₂ Y₃ d₀ r₀ :=
    ⟨ha₀, hb₀, hΞ₀, s1₀, s2₀, s3₀, sr₀, rf1₀, st1₀, rf2₀, up₀, tor₀, q₀⟩
  have ml : ∀ l, MemberModels A B i μ M (a l) (b l) (Ξ l) (X₁ l) (X₂ l) (X₃ l) (d l) (r l) := fun l =>
    ⟨(hst l).1, (hst l).2.1, (hst l).2.2, s1 l, (h2 l).1, s3 l, sr l, rf1 l, st1 l, (h2 l).2.1, up l, tor l, q l⟩
  refine ⟨r₀, r, isSlice_of_memberModels L C Fm hc hM m0, fun l => ⟨isSlice_of_memberModels L C Fm hc hM (ml l), fun u w ws0 wsl he =>
    isEquivalentAt_of_memberModels L C Fm hc hM m0 (ml l) (fun u hu e => (h2 l).2.2 u hu e) ws0 wsl he⟩⟩
end Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
