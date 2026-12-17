import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.LocalizedFrames.PointwisePrincipalization
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Patching.CenterInBlowup
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.WallBlowupCompatibleWithCube
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions
universe u
variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k]

section
variable {K : Type u} [Field K] [Algebra k K]

theorem hasLogTaylorExpansion_congr {π π' : IdealSheaf vk K} {R : Subalgebra vk.integer K} (h : π R = π' R)
    (P : ∀ σ : Type, (K → MvPowerSeries σ K) → Prop) : HasLogTaylorExpansion π R P ↔ HasLogTaylorExpansion π' R P := by
  unfold HasLogTaylorExpansion
  rw [h]

theorem hasLogCoordinates_congr {π π' : IdealSheaf vk K} {R : Subalgebra vk.integer K} (h : π R = π' R) :
    HasLogCoordinates π R ↔ HasLogCoordinates π' R := by
  unfold HasLogCoordinates
  rw [h]

theorem monomials_congr {π π' : IdealSheaf vk K} {R : Subalgebra vk.integer K} (h : π R = π' R) :
    monomials π R = monomials π' R := by
  unfold monomials
  rw [h]

theorem isPointOfLogBlowup_congr {π π' : IdealSheaf vk K} {R S : Subalgebra vk.integer K} (h : π R = π' R) :
    IsPointOfLogBlowup π R S ↔ IsPointOfLogBlowup π' R S := by
  unfold IsPointOfLogBlowup
  rw [monomials_congr h]

variable {j j' : ℕ}
theorem maxTaylorCoeffNorm_congr {F : EquivariantVarietyWithBoundary vk K j} {F' : EquivariantVarietyWithBoundary vk K j'} {s s' J J' : IdealSheaf vk K} {w : SeminormPoint vk K} (n : ℕ)
    (hc : ∀ R, IsCenterOnModel F s w R ↔ IsCenterOnModel F' s' w R) (hp : ∀ R, IsCenterOnModel F s w R → pullback F.X F.π R = pullback F'.X F'.π R)
    (hJ : ∀ R, IsCenterOnModel F s w R → pullback F.X J R = pullback F'.X J' R) : maxTaylorCoeffNorm F s J n w = maxTaylorCoeffNorm F' s' J' n w := by
  unfold maxTaylorCoeffNorm
  congr 1
  ext t
  constructor
  · rintro ⟨R, h, ht⟩
    refine ⟨R, (hc R).1 h, ?_⟩
    rw [← hasLogTaylorExpansion_congr (hp R h), ← hJ R h]
    exact ht
  · rintro ⟨R, h, ht⟩
    have h' := (hc R).2 h
    refine ⟨R, h', ?_⟩
    rw [hasLogTaylorExpansion_congr (hp R h'), hJ R h']
    exact ht

theorem hasLogCoordinatesAtCenter_congr {F : EquivariantVarietyWithBoundary vk K j} {F' : EquivariantVarietyWithBoundary vk K j'} {s s' : IdealSheaf vk K} {w : SeminormPoint vk K}
    (hc : ∀ R, IsCenterOnModel F s w R ↔ IsCenterOnModel F' s' w R) (hp : ∀ R, IsCenterOnModel F s w R → pullback F.X F.π R = pullback F'.X F'.π R) :
    HasLogCoordinatesAtCenter F s w ↔ HasLogCoordinatesAtCenter F' s' w := by
  constructor
  · rintro ⟨R, h, g⟩
    exact ⟨R, (hc R).1 h, (hasLogCoordinates_congr (hp R h)).1 g⟩
  · rintro ⟨R, h, g⟩
    have h' := (hc R).2 h
    exact ⟨R, h', (hasLogCoordinates_congr (hp R h')).2 g⟩

theorem exists_dominates_of_mem_normalizedBlowup {W : ModelSpace vk K} {J : IdealSheaf vk K} {R : Subalgebra vk.integer K} (h : R ∈ normalizedBlowup W J) :
    ∃ z ∈ W, Dominates R z := by
  obtain ⟨z, hz, -, -, -, -, -, -, hd⟩ := h
  exact ⟨z, hz, hd⟩

end

section
variable {A B : LocalizedFrame vk} {i : A.K →ₐ[k] B.K} {T : B.K} {N : ℕ} {s : IdealSheaf vk A.K} {V : ModelSpace vk A.K}
  {H a b c : IdealSheaf vk A.K} {M e : ℕ} {C : EquivariantVarietyWithBoundary vk B.K B.j} {c₀ c₁ : PresentationChain C C.X}

theorem isStableIdeal_of_appendsBallFamily (h : AppendsBallFamily (A := A) i T V c₀ c₁) {σ : IdealSheaf vk B.K} (hσ : c₁.IsStableIdeal C.X σ) :
    c₀.IsStableIdeal C.X σ := by
  obtain ⟨m, hm, -⟩ := h
  exact ⟨hσ.1, fun m' hm' => hσ.2 m' (by rw [hm]; exact List.mem_append_left _ hm')⟩

def ofFrameOfChain (C : EquivariantVarietyWithBoundary vk B.K B.j) (c₀ : PresentationChain C C.X) (pp : BoundaryIdealIsPrincipal C) : LocalizedFrame vk :=
  { K := B.K, j := B.j, F := C, c := c₀, pp := pp }

theorem exists_isStableIdeal_isCenterOnModel_iff (Fm : CubeFamilyProperties vk) (hR : IsBallFamilyRound A B i T N s V H a b c M e C c₀ c₁) {σ : IdealSheaf vk B.K}
    (hσ : c₀.IsStableIdeal C.X σ) :
    ∃ σ', B.IsStableIdeal σ' ∧ ∀ u ∈ C.tube C.X, ∀ R, IsCenterOnModel C σ u R ↔ IsCenterOnModel B.F σ' u R := by
  obtain ⟨I, d, hI, h⟩ := (Fm.localization_properties B _ C c₀ hR.set.loc).2.2.2.2.2.2 σ hσ
  exact ⟨I, hI, fun u hu R => (h u hu).2 R⟩

theorem tube_subset_frame_tube (Fm : CubeFamilyProperties vk) (hR : IsBallFamilyRound A B i T N s V H a b c M e C c₀ c₁) :
    C.tube C.X ⊆ B.F.tube B.variety :=
  (Fm.localization_properties B _ C c₀ hR.set.loc).2.1

theorem tube_variety_eq_frame_tube (Fm : CubeFamilyProperties vk) (hR : IsBallFamilyRound A B i T N s V H a b c M e C c₀ c₁) :
    C.tube C.X = B.F.tube C.X :=
  (Fm.localization_properties B _ C c₀ hR.set.loc).1

theorem pullback_boundaryIdeal_eq_of_dominates (Fm : CubeFamilyProperties vk) (hR : IsBallFamilyRound A B i T N s V H a b c M e C c₀ c₁)
    {R : Subalgebra vk.integer B.K} (hl : CommutativeAlgebra.IsLocalSubalgebra R)
    (hd : ∃ z ∈ C.X, Dominates R z) : pullback C.X C.π R = B.boundaryIdeal R :=
  ((Fm.localization_properties B _ C c₀ hR.set.loc).2.2.2.1 R hl hd).1

theorem pullback_pullback_eq_of_dominates (Fm : CubeFamilyProperties vk) (hR : IsBallFamilyRound A B i T N s V H a b c M e C c₀ c₁)
    {R : Subalgebra vk.integer B.K} (hl : CommutativeAlgebra.IsLocalSubalgebra R)
    (hd : ∃ z ∈ C.X, Dominates R z) (J : IdealSheaf vk B.K) : pullback C.X (pullback B.variety J) R = pullback B.variety J R :=
  ((Fm.localization_properties B _ C c₀ hR.set.loc).2.2.2.1 R hl hd).2 J

theorem pullback_boundaryIdeal_eq_of_isCenterOnModel (L : AlgebraicLemmas vk) (Fm : CubeFamilyProperties vk) (hR : IsBallFamilyRound A B i T N s V H a b c M e C c₀ c₁)
    {σ : IdealSheaf vk B.K} {u : B.Point} {R}
    (h : IsCenterOnModel C σ u R) : pullback C.X C.π R = B.boundaryIdeal R :=
  pullback_boundaryIdeal_eq_of_dominates Fm hR (L.valuation_point.cen_loc h.2) (exists_dominates_of_mem_normalizedBlowup h.1)

theorem pullback_pullback_eq_of_isCenterOnModel (L : AlgebraicLemmas vk) (Fm : CubeFamilyProperties vk) (hR : IsBallFamilyRound A B i T N s V H a b c M e C c₀ c₁)
    {σ : IdealSheaf vk B.K} {u : B.Point} {R}
    (h : IsCenterOnModel C σ u R) (J : IdealSheaf vk B.K) : pullback C.X (pullback B.variety J) R = pullback B.variety J R :=
  pullback_pullback_eq_of_dominates Fm hR (L.valuation_point.cen_loc h.2) (exists_dominates_of_mem_normalizedBlowup h.1) J

end
end Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.WallBlowupCompatibleWithCube
