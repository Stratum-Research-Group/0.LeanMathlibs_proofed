import Desingularization.SemistableReduction.PolydiscInvariance.BallTubeConditions
import Desingularization.FunctorialResolution.BlockChains.PolydiscInvariance.MonomialsAndModelCenters
open scoped BigOperators
open MvPowerSeries

namespace Desingularization.SemistableReduction.CubeTranslations.ConstantNormIffBallInUnitBall
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.Cubes
universe u
variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k]

theorem _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.ConstantNormIffBallInUnitBall.mem_tube_and_hasCenter_of_mem_tube_singleton (A : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k) {W : Desingularization.LogRegularModels.IdealSheaf k A.K} {x : Subalgebra k A.K} (hx : x ∈ Desingularization.LogRegularModels.normalizedBlowup A.space W) {w : A.Point}
    (hw : w ∈ A.F.tube {x}) : w ∈ A.F.tube A.space ∧ w.HasCenter x := by
  obtain ⟨hwR, hw1, R, hR, hc⟩ := hw
  rw [Set.mem_singleton_iff] at hR
  subst hR
  obtain ⟨R₀, hR₀, -, -, -, -, -, -, hd⟩ := hx
  exact ⟨⟨hwR, hw1, R₀, hR₀, hasCenter_of_dominates hc hd⟩, hc⟩

theorem _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.ConstantNormIffBallInUnitBall.coeff_bound_iff_ballSup_le_idealNorm (hC : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.NormCalculus k) (A : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k) {t W : Desingularization.LogRegularModels.IdealSheaf k A.K} (ht : A.F.IsAdmissibleIdeal A.space t) (hW : A.F.IsAdmissibleIdeal A.space W)
    {w : A.Point} (hw : w ∈ A.F.tube A.space) {y : Subalgebra k A.K} (hy : IsCenterOnNormalizedBlowup A.F t w y) (c : Desingularization.LogRegularModels.LogCoordinates y (A.uniformizerIdeal y))
    (τ : SeriesAlgHom k A.K (Fin c.r ⊕ Fin c.c ⊕ Fin c.d)) (hτ : IsDeformation τ) (hT : IsLogTranslation c 1 τ) {r : ℝ} (hr0 : 0 ≤ r)
    (hr1 : r ≤ 1) :
    ((∀ f ∈ Desingularization.LogRegularModels.pullback A.space W y, ∀ d, w.v (coeff d (τ f)) * r ^ Finsupp.degree d ≤ A.idealNorm W w) ↔
      ballSup A.F t W r w ≤ A.idealNorm W w) := by
  have hTay := (hC.taylorExpansion A.K A.j A.F t W ht hW w hw y hy c τ hτ hT).2 r hr0 hr1
  refine ⟨fun h => ?_, fun h f hf d => (hTay.1 f hf d).trans h⟩
  obtain ⟨f, hf, d, hfd⟩ := hTay.2
  rw [← hfd]
  exact h f hf d

theorem _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.ConstantNormIffBallInUnitBall.exists_isLogTranslation (hL : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalAlgebraInputs k) {K : Type u} [Field K] [Algebra k K] {π : Desingularization.LogRegularModels.IdealSheaf k K} {y : Subalgebra k K}
    (hy : IsPoint y) (c : Desingularization.LogRegularModels.LogCoordinates y (π y)) :
    ∃ τ : SeriesAlgHom k K (Fin c.r ⊕ Fin c.c ⊕ Fin c.d), IsDeformation τ ∧ IsLogTranslation c 1 τ := by
  obtain ⟨τ, h0, hT, -⟩ := (hL.taylorPt K π y hy c).1 1
  exact ⟨τ, h0, hT⟩

end Desingularization.SemistableReduction.CubeTranslations.ConstantNormIffBallInUnitBall
