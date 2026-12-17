import Desingularization.SemistableReduction.LocalDominatingModels.FrameWithChain
import Desingularization.FunctorialResolution.BlockChains.LocalDominatingModels.PointwiseOrderReduction
import Desingularization.FunctorialResolution.BlockChains.Patching.NormalizedBlowupCenter
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.Cubes.RoundExtendsToCube
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses
universe u
variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k]

section
variable {K : Type u} [Field K] [Algebra k K]

variable {j j' : ℕ}

end

section
variable {A B : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k} {i : A.K →ₐ[k] B.K} {T : B.K} {N : ℕ} {s : Desingularization.LogRegularModels.IdealSheaf k A.K} {V : Desingularization.LogRegularModels.Model k A.K}
  {H a b c : Desingularization.LogRegularModels.IdealSheaf k A.K} {M e : ℕ} {C : Desingularization.LogRegularModels.TorusInvariantPair k B.K B.j} {c₀ c₁ : _root_.Desingularization.FunctorialResolution.BlockChains.BallPresentations.PresentationChain C C.X}

theorem _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.RoundExtendsToCube.isStable_of_appendsBallFamily (h : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.AppendsBallFamily (A := A) i T V c₀ c₁) {σ : Desingularization.LogRegularModels.IdealSheaf k B.K} (hσ : c₁.IsStable C.X σ) : c₀.IsStable C.X σ := by
  obtain ⟨m, hm, -⟩ := h
  exact ⟨hσ.1, fun m' hm' => hσ.2 m' (by rw [hm]; exact List.mem_append_left _ hm')⟩

def _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.RoundExtendsToCube.frameWithChain (C : Desingularization.LogRegularModels.TorusInvariantPair k B.K B.j) (c₀ : _root_.Desingularization.FunctorialResolution.BlockChains.BallPresentations.PresentationChain C C.X) (pp : IsPrincipalUniformizer C) : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k :=
  { K := B.K, j := B.j, F := C, c := c₀, pp := pp }

theorem _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.RoundExtendsToCube.exists_isStable_isModelCenter_iff_of_isStable (Fm : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.CubeTorusBallProperties k) (hR : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.IsRoundConstruction A B i T N s V H a b c M e C c₀ c₁) {σ : Desingularization.LogRegularModels.IdealSheaf k B.K} (hσ : c₀.IsStable C.X σ) :
    ∃ σ', B.IsStable σ' ∧ ∀ u ∈ C.tube C.X, ∀ R, IsCenterOnNormalizedBlowup C σ u R ↔ IsCenterOnNormalizedBlowup B.F σ' u R := by
  obtain ⟨I, d, hI, h⟩ := (Fm.localizationProperties B _ C c₀ hR.set.loc).2.2.2.2.2.2 σ hσ
  exact ⟨I, hI, fun u hu R => (h u hu).2 R⟩

theorem _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.RoundExtendsToCube.tube_subset_frame_tube_space (Fm : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.CubeTorusBallProperties k) (hR : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.IsRoundConstruction A B i T N s V H a b c M e C c₀ c₁) : C.tube C.X ⊆ B.F.tube B.space :=
  (Fm.localizationProperties B _ C c₀ hR.set.loc).2.1

theorem _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.RoundExtendsToCube.tube_eq_frame_tube (Fm : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.CubeTorusBallProperties k) (hR : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.IsRoundConstruction A B i T N s V H a b c M e C c₀ c₁) : C.tube C.X = B.F.tube C.X :=
  (Fm.localizationProperties B _ C c₀ hR.set.loc).1

theorem _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.RoundExtendsToCube.pullback_boundaryIdeal_eq_of_dominates (Fm : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.CubeTorusBallProperties k) (hR : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.IsRoundConstruction A B i T N s V H a b c M e C c₀ c₁) {R : Subalgebra k B.K} (hl : BirationalAlgebra.IsLocalSubalgebra R)
    (hd : ∃ z ∈ C.X, Desingularization.LogRegularModels.Dominates R z) : Desingularization.LogRegularModels.pullback C.X C.π R = B.uniformizerIdeal R :=
  ((Fm.localizationProperties B _ C c₀ hR.set.loc).2.2.2.1 R hl hd).1

theorem _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.RoundExtendsToCube.pullback_pullback_eq_of_dominates (Fm : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.CubeTorusBallProperties k) (hR : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.IsRoundConstruction A B i T N s V H a b c M e C c₀ c₁) {R : Subalgebra k B.K} (hl : BirationalAlgebra.IsLocalSubalgebra R)
    (hd : ∃ z ∈ C.X, Desingularization.LogRegularModels.Dominates R z) (J : Desingularization.LogRegularModels.IdealSheaf k B.K) : Desingularization.LogRegularModels.pullback C.X (Desingularization.LogRegularModels.pullback B.space J) R = Desingularization.LogRegularModels.pullback B.space J R :=
  ((Fm.localizationProperties B _ C c₀ hR.set.loc).2.2.2.1 R hl hd).2 J

theorem _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.RoundExtendsToCube.pullback_boundaryIdeal_eq_of_isModelCenter (L : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalAlgebraInputs k) (Fm : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.CubeTorusBallProperties k) (hR : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.IsRoundConstruction A B i T N s V H a b c M e C c₀ c₁) {σ : Desingularization.LogRegularModels.IdealSheaf k B.K} {u : B.Point} {R}
    (h : IsCenterOnNormalizedBlowup C σ u R) : Desingularization.LogRegularModels.pullback C.X C.π R = B.uniformizerIdeal R :=
  _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.RoundExtendsToCube.pullback_boundaryIdeal_eq_of_dominates Fm hR (L.valuation_point.cen_loc h.2) (exists_dominates_of_mem_normalizedBlowup h.1)

theorem _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.RoundExtendsToCube.pullback_pullback_eq_of_isModelCenter (L : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalAlgebraInputs k) (Fm : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.CubeTorusBallProperties k) (hR : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.IsRoundConstruction A B i T N s V H a b c M e C c₀ c₁) {σ : Desingularization.LogRegularModels.IdealSheaf k B.K} {u : B.Point} {R}
    (h : IsCenterOnNormalizedBlowup C σ u R) (J : Desingularization.LogRegularModels.IdealSheaf k B.K) : Desingularization.LogRegularModels.pullback C.X (Desingularization.LogRegularModels.pullback B.space J) R = Desingularization.LogRegularModels.pullback B.space J R :=
  _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.RoundExtendsToCube.pullback_pullback_eq_of_dominates Fm hR (L.valuation_point.cen_loc h.2) (exists_dominates_of_mem_normalizedBlowup h.1) J

end
end Desingularization.SemistableReduction.Cubes.RoundExtendsToCube
