import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LocalDominatingModels.PointwiseOrderReduction
import Desingularization.SemistableReduction.Patching.NormalizedBlowupCenter
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.Cubes.RoundExtendsToCube
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses
universe u
variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k]

section
variable {K : Type u} [Field K] [Algebra k K]

theorem hasLogTaylorExpansion_congr {π π' : Desingularization.LogRegularModels.IdealSheaf k K} {R : Subalgebra k K} (h : π R = π' R)
    (P : ∀ σ : Type, (K → MvPowerSeries σ K) → Prop) : HasLogTaylorExpansion π R P ↔ HasLogTaylorExpansion π' R P := by
  unfold HasLogTaylorExpansion; rw [h]

theorem isLogRegular_congr {π π' : Desingularization.LogRegularModels.IdealSheaf k K} {R : Subalgebra k K} (h : π R = π' R) : Desingularization.LogRegularModels.IsLogRegular π R ↔ Desingularization.LogRegularModels.IsLogRegular π' R := by
  unfold Desingularization.LogRegularModels.IsLogRegular; rw [h]

theorem monomials_congr {π π' : Desingularization.LogRegularModels.IdealSheaf k K} {R : Subalgebra k K} (h : π R = π' R) : Desingularization.LogRegularModels.monomials π R = Desingularization.LogRegularModels.monomials π' R := by
  unfold Desingularization.LogRegularModels.monomials; rw [h]

theorem isLogBlowupPoint_congr {π π' : Desingularization.LogRegularModels.IdealSheaf k K} {R S : Subalgebra k K} (h : π R = π' R) : IsLogBlowupPoint π R S ↔ IsLogBlowupPoint π' R S := by
  unfold IsLogBlowupPoint; rw [monomials_congr h]

variable {j j' : ℕ}
theorem maxDerivNorm_congr {F : Desingularization.LogRegularModels.TorusInvariantPair k K j} {F' : Desingularization.LogRegularModels.TorusInvariantPair k K j'} {s s' J J' : Desingularization.LogRegularModels.IdealSheaf k K} {w : Desingularization.LogRegularModels.SeminormPoint k K} (n : ℕ)
    (hc : ∀ R, IsCenterOnNormalizedBlowup F s w R ↔ IsCenterOnNormalizedBlowup F' s' w R) (hp : ∀ R, IsCenterOnNormalizedBlowup F s w R → Desingularization.LogRegularModels.pullback F.X F.π R = Desingularization.LogRegularModels.pullback F'.X F'.π R)
    (hJ : ∀ R, IsCenterOnNormalizedBlowup F s w R → Desingularization.LogRegularModels.pullback F.X J R = Desingularization.LogRegularModels.pullback F'.X J' R) : maxDerivNorm F s J n w = maxDerivNorm F' s' J' n w := by
  unfold maxDerivNorm
  congr 1
  ext t
  constructor
  · rintro ⟨R, h, ht⟩
    refine ⟨R, (hc R).1 h, ?_⟩
    rw [← hasLogTaylorExpansion_congr (hp R h), ← hJ R h]; exact ht
  · rintro ⟨R, h, ht⟩
    have h' := (hc R).2 h
    refine ⟨R, h', ?_⟩
    rw [hasLogTaylorExpansion_congr (hp R h'), hJ R h']; exact ht

theorem isGoodAtCenter_congr {F : Desingularization.LogRegularModels.TorusInvariantPair k K j} {F' : Desingularization.LogRegularModels.TorusInvariantPair k K j'} {s s' : Desingularization.LogRegularModels.IdealSheaf k K} {w : Desingularization.LogRegularModels.SeminormPoint k K}
    (hc : ∀ R, IsCenterOnNormalizedBlowup F s w R ↔ IsCenterOnNormalizedBlowup F' s' w R) (hp : ∀ R, IsCenterOnNormalizedBlowup F s w R → Desingularization.LogRegularModels.pullback F.X F.π R = Desingularization.LogRegularModels.pullback F'.X F'.π R) :
    IsLogRegularAtCenterOnBlowup F s w ↔ IsLogRegularAtCenterOnBlowup F' s' w := by
  constructor
  · rintro ⟨R, h, g⟩; exact ⟨R, (hc R).1 h, (isLogRegular_congr (hp R h)).1 g⟩
  · rintro ⟨R, h, g⟩; have h' := (hc R).2 h; exact ⟨R, h', (isLogRegular_congr (hp R h')).2 g⟩

theorem exists_dominates_of_mem_normalizedBlowup {W : Desingularization.LogRegularModels.Model k K} {J : Desingularization.LogRegularModels.IdealSheaf k K} {R : Subalgebra k K} (h : R ∈ Desingularization.LogRegularModels.normalizedBlowup W J) : ∃ z ∈ W, Desingularization.LogRegularModels.Dominates R z := by
  obtain ⟨z, hz, -, -, -, -, -, -, hd⟩ := h
  exact ⟨z, hz, hd⟩

end

section
variable {A B : LocalizedFrame k} {i : A.K →ₐ[k] B.K} {T : B.K} {N : ℕ} {s : Desingularization.LogRegularModels.IdealSheaf k A.K} {V : Desingularization.LogRegularModels.Model k A.K}
  {H a b c : Desingularization.LogRegularModels.IdealSheaf k A.K} {M e : ℕ} {C : Desingularization.LogRegularModels.TorusInvariantPair k B.K B.j} {c₀ c₁ : PresentationChain C C.X}

theorem isStable_of_appendsBallFamily (h : AppendsBallFamily (A := A) i T V c₀ c₁) {σ : Desingularization.LogRegularModels.IdealSheaf k B.K} (hσ : c₁.IsStable C.X σ) : c₀.IsStable C.X σ := by
  obtain ⟨m, hm, -⟩ := h
  exact ⟨hσ.1, fun m' hm' => hσ.2 m' (by rw [hm]; exact List.mem_append_left _ hm')⟩

def frameWithChain (C : Desingularization.LogRegularModels.TorusInvariantPair k B.K B.j) (c₀ : PresentationChain C C.X) (pp : IsPrincipalUniformizer C) : LocalizedFrame k :=
  { K := B.K, j := B.j, F := C, c := c₀, pp := pp }

theorem exists_isStable_isModelCenter_iff_of_isStable (Fm : CubeTorusBallProperties k) (hR : IsRoundConstruction A B i T N s V H a b c M e C c₀ c₁) {σ : Desingularization.LogRegularModels.IdealSheaf k B.K} (hσ : c₀.IsStable C.X σ) :
    ∃ σ', B.IsStable σ' ∧ ∀ u ∈ C.tube C.X, ∀ R, IsCenterOnNormalizedBlowup C σ u R ↔ IsCenterOnNormalizedBlowup B.F σ' u R := by
  obtain ⟨I, d, hI, h⟩ := (Fm.localizationProperties B _ C c₀ hR.set.loc).2.2.2.2.2.2 σ hσ
  exact ⟨I, hI, fun u hu R => (h u hu).2 R⟩

theorem tube_subset_frame_tube_space (Fm : CubeTorusBallProperties k) (hR : IsRoundConstruction A B i T N s V H a b c M e C c₀ c₁) : C.tube C.X ⊆ B.F.tube B.space :=
  (Fm.localizationProperties B _ C c₀ hR.set.loc).2.1

theorem tube_eq_frame_tube (Fm : CubeTorusBallProperties k) (hR : IsRoundConstruction A B i T N s V H a b c M e C c₀ c₁) : C.tube C.X = B.F.tube C.X :=
  (Fm.localizationProperties B _ C c₀ hR.set.loc).1

theorem pullback_boundaryIdeal_eq_of_dominates (Fm : CubeTorusBallProperties k) (hR : IsRoundConstruction A B i T N s V H a b c M e C c₀ c₁) {R : Subalgebra k B.K} (hl : BirationalAlgebra.IsLocalSubalgebra R)
    (hd : ∃ z ∈ C.X, Desingularization.LogRegularModels.Dominates R z) : Desingularization.LogRegularModels.pullback C.X C.π R = B.uniformizerIdeal R :=
  ((Fm.localizationProperties B _ C c₀ hR.set.loc).2.2.2.1 R hl hd).1

theorem pullback_pullback_eq_of_dominates (Fm : CubeTorusBallProperties k) (hR : IsRoundConstruction A B i T N s V H a b c M e C c₀ c₁) {R : Subalgebra k B.K} (hl : BirationalAlgebra.IsLocalSubalgebra R)
    (hd : ∃ z ∈ C.X, Desingularization.LogRegularModels.Dominates R z) (J : Desingularization.LogRegularModels.IdealSheaf k B.K) : Desingularization.LogRegularModels.pullback C.X (Desingularization.LogRegularModels.pullback B.space J) R = Desingularization.LogRegularModels.pullback B.space J R :=
  ((Fm.localizationProperties B _ C c₀ hR.set.loc).2.2.2.1 R hl hd).2 J

theorem pullback_boundaryIdeal_eq_of_isModelCenter (L : LocalAlgebraInputs k) (Fm : CubeTorusBallProperties k) (hR : IsRoundConstruction A B i T N s V H a b c M e C c₀ c₁) {σ : Desingularization.LogRegularModels.IdealSheaf k B.K} {u : B.Point} {R}
    (h : IsCenterOnNormalizedBlowup C σ u R) : Desingularization.LogRegularModels.pullback C.X C.π R = B.uniformizerIdeal R :=
  pullback_boundaryIdeal_eq_of_dominates Fm hR (L.valuation_point.cen_loc h.2) (exists_dominates_of_mem_normalizedBlowup h.1)

theorem pullback_pullback_eq_of_isModelCenter (L : LocalAlgebraInputs k) (Fm : CubeTorusBallProperties k) (hR : IsRoundConstruction A B i T N s V H a b c M e C c₀ c₁) {σ : Desingularization.LogRegularModels.IdealSheaf k B.K} {u : B.Point} {R}
    (h : IsCenterOnNormalizedBlowup C σ u R) (J : Desingularization.LogRegularModels.IdealSheaf k B.K) : Desingularization.LogRegularModels.pullback C.X (Desingularization.LogRegularModels.pullback B.space J) R = Desingularization.LogRegularModels.pullback B.space J R :=
  pullback_pullback_eq_of_dominates Fm hR (L.valuation_point.cen_loc h.2) (exists_dominates_of_mem_normalizedBlowup h.1) J

end
end Desingularization.SemistableReduction.Cubes.RoundExtendsToCube
