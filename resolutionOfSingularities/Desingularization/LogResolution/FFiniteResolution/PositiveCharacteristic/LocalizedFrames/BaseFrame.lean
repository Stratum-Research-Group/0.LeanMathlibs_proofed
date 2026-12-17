import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FFiniteCharPos
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LocalizedFrames.RadiusFunction
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LocalPrincipalization.CentersInNormalizedBlowup
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.RoundOnCube
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates
universe u
variable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

section
variable {K : Type u} [Field K] [Algebra k K]

theorem hasTaylorFamily_congr {π π' : IdealSheaf k K} {R : Subalgebra k K} (h : π R = π' R)
    (P : ∀ σ : Type, (K → MvPowerSeries σ K) → Prop) : HasTaylorFamily π R P ↔ HasTaylorFamily π' R P := by
  unfold HasTaylorFamily; rw [h]

theorem isLogRegular_congr {π π' : IdealSheaf k K} {R : Subalgebra k K} (h : π R = π' R) : IsLogRegular π R ↔ IsLogRegular π' R := by
  unfold IsLogRegular; rw [h]

theorem monomials_congr {π π' : IdealSheaf k K} {R : Subalgebra k K} (h : π R = π' R) : monomials π R = monomials π' R := by
  unfold monomials; rw [h]

theorem isLogBlowupPoint_congr {π π' : IdealSheaf k K} {R S : Subalgebra k K} (h : π R = π' R) : IsLogBlowupPoint π R S ↔ IsLogBlowupPoint π' R S := by
  unfold IsLogBlowupPoint; rw [monomials_congr h]

variable {j j' : ℕ}
theorem maxDerivNorm_congr {F : TorusVarietyWithBoundary k K j} {F' : TorusVarietyWithBoundary k K j'} {s s' J J' : IdealSheaf k K} {w : SeminormPoint k K} (n : ℕ)
    (hc : ∀ R, IsCenterOnBlowup F s w R ↔ IsCenterOnBlowup F' s' w R) (hp : ∀ R, IsCenterOnBlowup F s w R → pullback F.X F.π R = pullback F'.X F'.π R)
    (hJ : ∀ R, IsCenterOnBlowup F s w R → pullback F.X J R = pullback F'.X J' R) : maxDerivNorm F s J n w = maxDerivNorm F' s' J' n w := by
  unfold maxDerivNorm
  congr 1
  ext t
  constructor
  · rintro ⟨R, h, ht⟩
    refine ⟨R, (hc R).1 h, ?_⟩
    rw [← hasTaylorFamily_congr (hp R h), ← hJ R h]; exact ht
  · rintro ⟨R, h, ht⟩
    have h' := (hc R).2 h
    refine ⟨R, h', ?_⟩
    rw [hasTaylorFamily_congr (hp R h'), hJ R h']; exact ht

theorem isLogRegularAtCenter_congr {F : TorusVarietyWithBoundary k K j} {F' : TorusVarietyWithBoundary k K j'} {s s' : IdealSheaf k K} {w : SeminormPoint k K}
    (hc : ∀ R, IsCenterOnBlowup F s w R ↔ IsCenterOnBlowup F' s' w R) (hp : ∀ R, IsCenterOnBlowup F s w R → pullback F.X F.π R = pullback F'.X F'.π R) :
    IsLogRegularAtCenter F s w ↔ IsLogRegularAtCenter F' s' w := by
  constructor
  · rintro ⟨R, h, g⟩; exact ⟨R, (hc R).1 h, (isLogRegular_congr (hp R h)).1 g⟩
  · rintro ⟨R, h, g⟩; have h' := (hc R).2 h; exact ⟨R, h', (isLogRegular_congr (hp R h')).2 g⟩

theorem exists_dominates_of_mem_normalizedBlowup {W : BirationalSpace k K} {J : IdealSheaf k K} {R : Subalgebra k K} (h : R ∈ normalizedBlowup W J) : ∃ z ∈ W, Dominates R z := by
  obtain ⟨z, hz, -, -, -, -, -, -, hd⟩ := h
  exact ⟨z, hz, hd⟩

end

section
variable {A B : LocalizedFrame k} {i : A.K →ₐ[k] B.K} {T : B.K} {N : ℕ} {s : IdealSheaf k A.K} {V : BirationalSpace k A.K}
  {H a b c : IdealSheaf k A.K} {M e : ℕ} {C : TorusVarietyWithBoundary k B.K B.j} {c₀ c₁ : PresentationChain C C.X}

theorem isStableIdeal_of_appendsBallFamily (h : AppendsBallFamily (A := A) i T V c₀ c₁) {σ : IdealSheaf k B.K} (hσ : c₁.IsStableIdeal C.X σ) : c₀.IsStableIdeal C.X σ := by
  obtain ⟨m, hm, -⟩ := h
  exact ⟨hσ.1, fun m' hm' => hσ.2 m' (by rw [hm]; exact List.mem_append_left _ hm')⟩

def baseFrame (C : TorusVarietyWithBoundary k B.K B.j) (c₀ : PresentationChain C C.X) (pp : BoundaryIdealPrincipal C) : LocalizedFrame k :=
  { K := B.K, j := B.j, F := C, c := c₀, pp := pp }

theorem exists_isStable_isCenterOnModel_iff (Fm : FamilyProperties k) (hR : IsBallRound A B i T N s V H a b c M e C c₀ c₁) {σ : IdealSheaf k B.K} (hσ : c₀.IsStableIdeal C.X σ) :
    ∃ σ', B.IsStable σ' ∧ ∀ u ∈ C.tube C.X, ∀ R, IsCenterOnBlowup C σ u R ↔ IsCenterOnBlowup B.F σ' u R := by
  obtain ⟨I, d, hI, h⟩ := (Fm.localizationProperties B _ C c₀ hR.set.loc).2.2.2.2.2.2 σ hσ
  exact ⟨I, hI, fun u hu R => (h u hu).2 R⟩

theorem tube_subset_frame_tube (Fm : FamilyProperties k) (hR : IsBallRound A B i T N s V H a b c M e C c₀ c₁) : C.tube C.X ⊆ B.F.tube B.space :=
  (Fm.localizationProperties B _ C c₀ hR.set.loc).2.1

theorem tube_eq_frame_tube (Fm : FamilyProperties k) (hR : IsBallRound A B i T N s V H a b c M e C c₀ c₁) : C.tube C.X = B.F.tube C.X :=
  (Fm.localizationProperties B _ C c₀ hR.set.loc).1

theorem pullback_boundaryIdeal_eq_of_dominates (Fm : FamilyProperties k) (hR : IsBallRound A B i T N s V H a b c M e C c₀ c₁) {R : Subalgebra k B.K} (hl : BirationalSubalgebras.IsLocalSubalgebra R)
    (hd : ∃ z ∈ C.X, Dominates R z) : pullback C.X C.π R = B.boundaryIdeal R :=
  ((Fm.localizationProperties B _ C c₀ hR.set.loc).2.2.2.1 R hl hd).1

theorem pullback_pullback_eq_of_dominates (Fm : FamilyProperties k) (hR : IsBallRound A B i T N s V H a b c M e C c₀ c₁) {R : Subalgebra k B.K} (hl : BirationalSubalgebras.IsLocalSubalgebra R)
    (hd : ∃ z ∈ C.X, Dominates R z) (J : IdealSheaf k B.K) : pullback C.X (pullback B.space J) R = pullback B.space J R :=
  ((Fm.localizationProperties B _ C c₀ hR.set.loc).2.2.2.1 R hl hd).2 J

theorem pullback_boundaryIdeal_eq_of_isCenterOnModel (L : CommutativeAlgebraHypotheses k) (Fm : FamilyProperties k) (hR : IsBallRound A B i T N s V H a b c M e C c₀ c₁) {σ : IdealSheaf k B.K} {u : B.Point} {R}
    (h : IsCenterOnBlowup C σ u R) : pullback C.X C.π R = B.boundaryIdeal R :=
  pullback_boundaryIdeal_eq_of_dominates Fm hR (L.valuation_point.cen_loc h.2) (exists_dominates_of_mem_normalizedBlowup h.1)

theorem pullback_pullback_eq_of_isCenterOnModel (L : CommutativeAlgebraHypotheses k) (Fm : FamilyProperties k) (hR : IsBallRound A B i T N s V H a b c M e C c₀ c₁) {σ : IdealSheaf k B.K} {u : B.Point} {R}
    (h : IsCenterOnBlowup C σ u R) (J : IdealSheaf k B.K) : pullback C.X (pullback B.space J) R = pullback B.space J R :=
  pullback_pullback_eq_of_dominates Fm hR (L.valuation_point.cen_loc h.2) (exists_dominates_of_mem_normalizedBlowup h.1) J

end
end Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.RoundOnCube
