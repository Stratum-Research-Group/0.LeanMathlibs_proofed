import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LocalDominatingModels.StableIdealOfGammaRadius
open scoped BigOperators
namespace Desingularization.SemistableReduction.Cubes.ExistsGammaRadius
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses Desingularization.SemistableReduction.Cubes
universe u
variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k]

theorem hasCenter_of_dominates {K : Type u} [Field K] [Algebra k K] {w : Desingularization.LogRegularModels.SeminormPoint k K} {S y : Subalgebra k K}
    (hc : w.HasCenter S) (hd : Desingularization.LogRegularModels.Dominates S y) : w.HasCenter y := by
  refine ⟨le_trans hd.1 hc.1, fun f hf => ⟨(hc.2 f (hd.1 hf)).1, ?_⟩⟩
  rw [(hc.2 f (hd.1 hf)).2]
  constructor
  · intro h hU
    exact h ⟨hd.1 hU.1, hU.2.1, hd.1 hU.2.2⟩
  · intro h
    exact (hd.2 ⟨hf, h⟩).2

theorem tube_mono {K : Type u} [Field K] [Algebra k K] {j : ℕ} (F : Desingularization.LogRegularModels.TorusInvariantPair k K j) {V W : Desingularization.LogRegularModels.Model k K} (h : V ⊆ W) :
    F.tube V ⊆ F.tube W := fun _ ⟨h1, h2, R, hR, hc⟩ => ⟨h1, h2, R, h hR, hc⟩

theorem gammaRadius_congr (A : LocalizedFrame k) {s s' J : Desingularization.LogRegularModels.IdealSheaf k A.K} {w : A.Point} (ν : ℕ)
    (hD : ∀ n, maxDerivNorm A.F s' J n w = maxDerivNorm A.F s J n w) (hB : ballSup A.F s' J 1 w = ballSup A.F s J 1 w) :
    gammaRadius A s' J ν w = gammaRadius A s J ν w := by
  unfold gammaRadius
  simp only [hD, hB]

theorem tube_normalizedBlowup (L : LocalAlgebraInputs k) (A : LocalizedFrame k) {t : Desingularization.LogRegularModels.IdealSheaf k A.K} (ht : A.F.IsAdmissibleIdeal A.space t) :
    A.F.tube (Desingularization.LogRegularModels.normalizedBlowup A.space t) = A.F.tube A.space :=
  (L.model.var (L.model.isModel_blowup (L.model.self A.F).1 ht)).2.2.2.2.1

theorem dominates_top_top {K : Type u} [Field K] [Algebra k K] : Desingularization.LogRegularModels.Dominates (⊤ : Subalgebra k K) ⊤ :=
  ⟨le_rfl, fun _ h => h⟩

end Desingularization.SemistableReduction.Cubes.ExistsGammaRadius
