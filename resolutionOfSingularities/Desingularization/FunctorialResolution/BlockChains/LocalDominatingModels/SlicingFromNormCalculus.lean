import Desingularization.SemistableReduction.LocalDominatingModels.SlicingFromNormCalculus
import Desingularization.FunctorialResolution.BlockChains.LocalDominatingModels.WallModelSequences
namespace Desingularization.SemistableReduction.Cubes
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses Desingularization.SemistableReduction.Cubes.ExistsSimultaneousSlices
universe u
variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k]

theorem _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.slicing_of_normCalculus (L : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalAlgebraInputs k) (Fm : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.CubeTorusBallProperties k) (C : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.NormCalculus k) : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsSimultaneousSlices k := by
  intro A B i μ N M n a₀ b₀ Ξ₀ a b Ξ hc hM ha₀ hb₀ hΞ₀ hst
  have step : ∀ (a' b' : Desingularization.LogRegularModels.IdealSheaf k A.K) (Ξ' : Desingularization.LogRegularModels.IdealSheaf k B.K), A.IsStable a' → A.IsStable b' → B.IsStable Ξ' → ∃ X₁, B.IsStable X₁ ∧
      IsLogRefinement B.F Ξ' X₁ ∧ ∀ u ∈ B.F.tube B.space, B.ModelBoundsTaylorNorm Ξ' (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsSimultaneousSlices.principalizedIdeal A B i μ M a' b') u →
        IsPrincipalAtCenterOnBlowup B.F X₁ (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsSimultaneousSlices.principalizedIdeal A B i μ M a' b') u := by
    intro a' b' Ξ' ha hb hΞ
    exact C.see.step B Ξ' _ hΞ
      (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsSimultaneousSlices.isStable_mulIdeal C (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsSimultaneousSlices.isStable_pullAlong Fm hc ha) (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsSimultaneousSlices.isStable_mulIdeal C (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsSimultaneousSlices.isStable_pullAlong Fm hc hb) (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsSimultaneousSlices.isStable_wallIdeal C Fm hc M ha hb)))
  have tq : ∀ (a' b' : Desingularization.LogRegularModels.IdealSheaf k A.K) (X : Desingularization.LogRegularModels.IdealSheaf k B.K), A.IsStable a' → A.IsStable b' → B.IsStable X →
      ∃ (X₃ : Desingularization.LogRegularModels.IdealSheaf k B.K) (d : ℕ) (r : Desingularization.LogRegularModels.IdealSheaf k A.K), B.IsStable X₃ ∧ A.IsStable r ∧
      (∀ R'' ∈ Desingularization.LogRegularModels.normalizedBlowup B.space X₃, ∃ R' ∈ Desingularization.LogRegularModels.normalizedBlowup B.space X, Desingularization.LogRegularModels.Dominates R'' R') ∧
      (∀ R' ∈ Desingularization.LogRegularModels.normalizedBlowup B.space X, IsOnWall i A.space μ M a' b' R' →
        Desingularization.LogRegularModels.integralClosureIdeal R' (Desingularization.LogRegularModels.pullback B.space X₃ R') = Desingularization.LogRegularModels.integralClosureIdeal R' (mulIdeal (powIdeal (Desingularization.LogRegularModels.pullback B.space X) d) (torificIdeal i μ M) R') ∧
        (Desingularization.LogRegularModels.IsLogRegular B.uniformizerIdeal R' → ∀ R'' ∈ Desingularization.LogRegularModels.normalizedBlowup B.space X₃, Desingularization.LogRegularModels.Dominates R'' R' →
          Desingularization.LogRegularModels.IsLogRegular B.uniformizerIdeal R'' ∧ Desingularization.LogRegularModels.IsLogRegular A.uniformizerIdeal (R''.comap i))) ∧
      ∀ R' ∈ Desingularization.LogRegularModels.normalizedBlowup B.space X₃, IsOnWall i A.space μ M a' b' R' → R'.comap i ∈ Desingularization.LogRegularModels.normalizedBlowup A.space r ∧
        IsPrincipalAt (Desingularization.LogRegularModels.pullback A.space a') (R'.comap i) ∧ IsPrincipalAt (Desingularization.LogRegularModels.pullback A.space b') (R'.comap i) ∧
        R' ∈ Desingularization.LogRegularModels.normalizedBlowup B.space (mulIdeal (pullAlong i A.space r) (wallIdeal i A.space μ M a' b')) := by
    intro a' b' X ha hb hX
    obtain ⟨X₃, d, -, hs3, hup, htor⟩ := Fm.torify A B i μ N M a' b' X hc hM ha hb hX
    obtain ⟨r, hr, hq⟩ := Fm.quot A B i μ N M a' b' X₃ hc hM ha hb hs3
    exact ⟨X₃, d, r, hs3, hr, hup, htor, hq⟩
  obtain ⟨Y₁, s1₀, rf1₀, st1₀⟩ := step a₀ b₀ Ξ₀ ha₀ hb₀ hΞ₀
  choose X₁ s1 rf1 st1 using fun l => step (a l) (b l) (Ξ l) (hst l).1 (hst l).2.1 (hst l).2.2
  obtain ⟨Y₂, X₂, s2₀, rf2₀, h2⟩ := C.see.characterDegree B n Y₁ X₁ s1₀ s1
  obtain ⟨Y₃, d₀, r₀, s3₀, sr₀, up₀, tor₀, q₀⟩ := tq a₀ b₀ Y₂ ha₀ hb₀ s2₀
  choose X₃ d r s3 sr up tor q using fun l => tq (a l) (b l) (X₂ l) (hst l).1 (hst l).2.1 (h2 l).1
  have m0 : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsSimultaneousSlices.IsWallModelSequence A B i μ M a₀ b₀ Ξ₀ Y₁ Y₂ Y₃ d₀ r₀ :=
    ⟨ha₀, hb₀, hΞ₀, s1₀, s2₀, s3₀, sr₀, rf1₀, st1₀, rf2₀, up₀, tor₀, q₀⟩
  have ml : ∀ l, _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsSimultaneousSlices.IsWallModelSequence A B i μ M (a l) (b l) (Ξ l) (X₁ l) (X₂ l) (X₃ l) (d l) (r l) := fun l =>
    ⟨(hst l).1, (hst l).2.1, (hst l).2.2, s1 l, (h2 l).1, s3 l, sr l, rf1 l, st1 l,
      (h2 l).2.1, up l, tor l, q l⟩
  refine ⟨r₀, r, _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsSimultaneousSlices.isSlice_of_isWallModelSequence L C Fm hc hM m0, fun l =>
    ⟨_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsSimultaneousSlices.isSlice_of_isWallModelSequence L C Fm hc hM (ml l), fun u w ws0 wsl he =>
      _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsSimultaneousSlices.boundsMutually_of_isWallModelSequence L C Fm hc hM m0 (ml l) (fun u hu e => (h2 l).2.2 u hu e) ws0 wsl he⟩⟩
end Desingularization.SemistableReduction.Cubes
