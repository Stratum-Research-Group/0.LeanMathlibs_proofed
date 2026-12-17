import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.LocalizedFrames.TorificIdeals
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.CubeTowers
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions
universe u
variable {k : Type u} [Field k] (vk : Valuation k NNReal) [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k]

def ExistsCube : Prop := ∀ (A : LocalizedFrame vk) (K' : Type u) [Field K'] [Algebra k K'] (i : A.K →ₐ[k] K') (ι : Type) [Fintype ι]
  (v : ι → K') (N : ι → ℕ), (∀ a, 0 < N a) → AlgebraicIndependent i.fieldRange v →
  IntermediateField.adjoin k (Set.range i ∪ Set.range v) = ⊤ →
  ∃ (j' : ℕ) (F' : EquivariantVarietyWithBoundary vk K' j') (c' : PresentationChain F' F'.X) (pp : BoundaryIdealIsPrincipal F'), IsCube A ⟨K', j', F', c', pp⟩ i v N
def IsCubeRefl : Prop := ∀ (A : LocalizedFrame vk) (ι : Type) [Fintype ι] [IsEmpty ι] (v : ι → A.K) (N : ι → ℕ),
  IsCube A A (AlgHom.id k A.K) v N
def IsCubeOfComp : Prop := ∀ (A B C : LocalizedFrame vk) (i : A.K →ₐ[k] B.K) (h : B.K →ₐ[k] C.K) (ι κ ι' : Type) [Fintype ι]
  [Fintype κ] [Fintype ι'] (e : ι ⊕ κ ≃ ι') (v : ι → B.K) (v' : ι' → C.K) (N' : ι' → ℕ),
  IsCube A B i v (fun a => N' (e (Sum.inl a))) → IsCube A C (h.comp i) v' N' → (∀ a, h (v a) = v' (e (Sum.inl a))) →
  IsCube B C h (fun a => v' (e (Sum.inr a))) (fun a => N' (e (Sum.inr a)))
def CubeProperties : Prop := ∀ (A B : LocalizedFrame vk) (i : A.K →ₐ[k] B.K) (ι : Type) [Fintype ι] (v : ι → B.K) (N : ι → ℕ),
  IsCube A B i v N →
  B.degreeZeroTrdeg = A.degreeZeroTrdeg ∧ B.rank = A.rank + Fintype.card ι ∧ (∀ m, A.CodimLE m → B.CodimLE m) ∧
  (∀ J, A.IsStableIdeal J → B.IsStableIdeal (pullbackIdeal i A.variety J)) ∧
  (∀ J, IsCoherentIdealSheaf A.variety J → IsCosupportedIn A.variety J A.F.π → IsCoherentIdealSheaf B.variety (pullbackIdeal i A.variety J) ∧ IsCosupportedIn B.variety (pullbackIdeal i A.variety J) B.F.π) ∧
  (∀ a, B.IsStableIdeal (principalIdeal (v a)) ∧ ∀ R' ∈ B.variety, v a ∈ monomials B.F.π R') ∧
  (∀ u ∈ B.F.tube B.variety, ∃ w ∈ A.F.tube A.variety, IsRestriction i u w ∧ B.idealNorm B.F.π u = A.idealNorm A.F.π w ∧
    (∀ J, IsCoherentIdealSheaf A.variety J → B.idealNorm (pullbackIdeal i A.variety J) u = A.idealNorm J w) ∧
    ∀ s, A.F.IsAdmissibleIdeal A.variety s → ∀ y y', IsCenterOnModel A.F s w y → IsCenterOnModel B.F (pullbackIdeal i A.variety s) u y' → Dominates y' (y.map (i.restrictScalars vk.integer))) ∧
  (∀ w ∈ A.F.tube A.variety, ∀ r : ι → ℝ, (∀ a, A.idealNorm A.F.π w ^ N a ≤ r a ∧ r a ≤ 1) →
    ∃ u ∈ B.F.tube B.variety, IsRestriction i u w ∧ ∀ a, u.v (v a) = r a) ∧
  (∀ s V, A.F.IsAdmissibleIdeal A.variety s → IsOpenSubspace V (normalizedBlowup A.variety s) → A.F.G.IsCoveredByHomogeneousCharts V → ∀ J', B.F.IsAdmissibleIdeal B.variety J' →
    let V' := {z ∈ normalizedBlowup B.variety (idealMul (pullbackIdeal i A.variety s) J') | ∃ y ∈ V, Dominates z (y.map (i.restrictScalars vk.integer))};
    IsOpenSubspace V' (normalizedBlowup B.variety (idealMul (pullbackIdeal i A.variety s) J')) ∧ B.F.G.IsCoveredByHomogeneousCharts V')
def CubeHasLogCoordinates : Prop := ∀ (A B : LocalizedFrame vk) (i : A.K →ₐ[k] B.K) (ι : Type) [Fintype ι] (v : ι → B.K) (N : ι → ℕ),
  IsCube A B i v N → ∀ s, A.F.IsAdmissibleIdeal A.variety s → ∀ u ∈ B.F.tube B.variety, ∀ w, IsRestriction i u w → HasLogCoordinatesAtCenter A.F s w →
  HasLogCoordinatesAtCenter B.F (pullbackIdeal i A.variety s) u ∧ ∀ J, A.F.IsAdmissibleIdeal A.variety J →
    (∀ n, maxTaylorCoeffNorm B.F (pullbackIdeal i A.variety s) (pullbackIdeal i A.variety J) n u = maxTaylorCoeffNorm A.F s J n w) ∧
    ∀ r, 0 ≤ r → r ≤ 1 → supNormOnBall B.F (pullbackIdeal i A.variety s) (pullbackIdeal i A.variety J) r u = supNormOnBall A.F s J r w
def WallWeightIdealIsMonomial : Prop := ∀ (A B : LocalizedFrame vk) (i : A.K →ₐ[k] B.K) (μ : B.K) (N : ℕ), IsCubeInOneVariable A B i μ N →
  ∀ s, A.F.IsAdmissibleIdeal A.variety s → ∀ u ∈ B.F.tube B.variety, ∀ w, IsRestriction i u w → HasLogCoordinatesAtCenter A.F s w → ∀ y' R', IsCenterOnModel B.F (pullbackIdeal i A.variety s) u y' →
  IsPointOfLogBlowup B.boundaryIdeal y' R' → ∀ l, IsMonomialIdeal B.boundaryIdeal (weightIdeal i μ l) R'
def WallTorification : Prop := ∀ (A B : LocalizedFrame vk) (i : A.K →ₐ[k] B.K) (μ : B.K) (N M : ℕ) (a b : IdealSheaf vk A.K) (Ξ : IdealSheaf vk B.K),
  IsCubeInOneVariable A B i μ N → 0 < M → A.IsStableIdeal a → A.IsStableIdeal b → B.IsStableIdeal Ξ → ∃ (Ξ' : IdealSheaf vk B.K) (d : ℕ), 0 < d ∧ B.IsStableIdeal Ξ' ∧
    (∀ R'' ∈ normalizedBlowup B.variety Ξ', ∃ R' ∈ normalizedBlowup B.variety Ξ, Dominates R'' R') ∧
    ∀ R' ∈ normalizedBlowup B.variety Ξ, IsPrincipalWithUnitRatio i A.variety μ M a b R' →
      integralClosureIdeal R' (pullback B.variety Ξ' R') = integralClosureIdeal R' (idealMul (idealPow (pullback B.variety Ξ) d) (torificIdeal i μ M) R') ∧
      (HasLogCoordinates B.boundaryIdeal R' → ∀ R'' ∈ normalizedBlowup B.variety Ξ', Dominates R'' R' → HasLogCoordinates B.boundaryIdeal R'' ∧ HasLogCoordinates A.boundaryIdeal (R''.comap (i.restrictScalars vk.integer)))
def WallQuotient : Prop := ∀ (A B : LocalizedFrame vk) (i : A.K →ₐ[k] B.K) (μ : B.K) (N M : ℕ) (a b : IdealSheaf vk A.K) (Ξ : IdealSheaf vk B.K),
  IsCubeInOneVariable A B i μ N → 0 < M → A.IsStableIdeal a → A.IsStableIdeal b → B.IsStableIdeal Ξ → ∃ r, A.IsStableIdeal r ∧
    ∀ R' ∈ normalizedBlowup B.variety Ξ, IsPrincipalWithUnitRatio i A.variety μ M a b R' → R'.comap (i.restrictScalars vk.integer) ∈ normalizedBlowup A.variety r ∧
      IsPrincipalAt (pullback A.variety a) (R'.comap (i.restrictScalars vk.integer)) ∧ IsPrincipalAt (pullback A.variety b) (R'.comap (i.restrictScalars vk.integer)) ∧
      R' ∈ normalizedBlowup B.variety (idealMul (pullbackIdeal i A.variety r) (levelIdeal i A.variety μ M a b))

def ExistsLocalization : Prop := ∀ (A : LocalizedFrame vk) (J : IdealSheaf vk A.K) (V : ModelSpace vk A.K), A.IsStableIdeal J → IsOpenSubspace V (normalizedBlowup A.variety J) → V.Nonempty →
  A.F.G.IsCoveredByHomogeneousCharts V → ∃ (F' : EquivariantVarietyWithBoundary vk A.K A.j) (c' : PresentationChain F' F'.X), F'.X = V ∧ IsLocalization A.F F' A.c c' J ∧ BoundaryIdealIsPrincipal F'
def LocalizationProperties : Prop := ∀ (A : LocalizedFrame vk) (J : IdealSheaf vk A.K) (F' : EquivariantVarietyWithBoundary vk A.K A.j) (c' : PresentationChain F' F'.X),
  IsLocalization A.F F' A.c c' J →
  F'.tube F'.X = A.F.tube F'.X ∧ F'.tube F'.X ⊆ A.F.tube A.variety ∧ F'.normalizedTube = A.F.normalizedTube ∩ F'.tube F'.X ∧
  (∀ R, CommutativeAlgebra.IsLocalSubalgebra R → (∃ z ∈ F'.X, Dominates R z) → pullback F'.X F'.π R = A.boundaryIdeal R ∧ ∀ I, pullback F'.X (pullback A.variety I) R = pullback A.variety I R) ∧
  (∀ m, A.CodimLE m → ∀ w ∈ F'.tube F'.X, c'.CodimLE F'.X w m) ∧
  (∀ I, A.F.IsAdmissibleIdeal A.variety I → F'.IsAdmissibleIdeal F'.X (pullback A.variety I) ∧ (A.IsStableIdeal I → c'.IsStableIdeal F'.X (pullback A.variety I)) ∧
    ∀ w ∈ F'.tube F'.X, idealNorm F'.X (pullback A.variety I) w = A.idealNorm I w ∧
      ∀ R, IsCenterOnModel F' (pullback A.variety I) w R ↔ IsCenterOnModel A.F (idealMul I J) w R) ∧
  ∀ I', c'.IsStableIdeal F'.X I' → ∃ (I : IdealSheaf vk A.K) (d : ℕ), A.IsStableIdeal I ∧ ∀ w ∈ F'.tube F'.X,
    A.idealNorm I w = A.idealNorm J w ^ d * idealNorm F'.X I' w ∧ ∀ R, IsCenterOnModel F' I' w R ↔ IsCenterOnModel A.F I w R
def StableIdealsRelatedOfCodimZero : Prop := ∀ (A : LocalizedFrame vk), A.CodimLE 0 → ∀ s J, A.IsStableIdeal s → A.IsStableIdeal J → ∀ w ∈ A.F.tube A.variety, HasLogCoordinatesAtCenter A.F s w → A.BoundsIdealAt s J w

variable {vk}
structure IsBallLocalization (A B : LocalizedFrame vk) (i : A.K →ₐ[k] B.K) (T : B.K) (N : ℕ) (s : IdealSheaf vk A.K) (V : ModelSpace vk A.K)
    (C : EquivariantVarietyWithBoundary vk B.K B.j) (c : PresentationChain C C.X) (J' : IdealSheaf vk B.K) : Prop where
  cube : IsCubeInOneVariable A B i T N
  st : A.IsStableIdeal s
  op : IsOpenSubspace V (normalizedBlowup A.variety s)
  inv : A.F.G.IsCoveredByHomogeneousCharts V
  good : ∀ y ∈ V, HasLogCoordinates A.boundaryIdeal y
  loc : IsLocalization B.F C B.c c J'
  ov : ∀ z ∈ C.X, ∃ y ∈ V, Dominates z (y.map (i.restrictScalars vk.integer))
def AppendsBallFamily {A B : LocalizedFrame vk} (i : A.K →ₐ[k] B.K) (T : B.K) (V : ModelSpace vk A.K) {C : EquivariantVarietyWithBoundary vk B.K B.j}
    (c c' : PresentationChain C C.X) : Prop :=
  ∃ m : PresentationFamily C.X, c'.M = c.M ++ [m] ∧ ∀ z ∈ C.X, ∀ p ∈ m.presentationsAt z, IsBallPresentationAt i A.boundaryIdeal V ![T] T z p
variable (vk)
def ExistsAppendBallFamily : Prop := ∀ (A B : LocalizedFrame vk) i T N s V C c J', IsBallLocalization A B i T N s V C c J' →
  (∀ z ∈ C.X, ∀ y ∈ V, Dominates z (y.map (i.restrictScalars vk.integer)) → ∀ p, IsBallPresentation i A.boundaryIdeal y ![T] T p → ∀ u ∈ B.F.tube {z},
    ∀ R₀ ∈ B.variety, Dominates z R₀ → ∀ f ∈ J' R₀, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.gaussNorm u (p.τ f) ≤ B.idealNorm J' u) →
  (∀ z ∈ C.X, IsUnitIn z T → HasLogCoordinates B.boundaryIdeal z) → ∃ c' : PresentationChain C C.X, AppendsBallFamily (A := A) i T V c c'
def CodimLEOfBallFamily : Prop := ∀ (A B : LocalizedFrame vk) i T N s V C c J' (c' : PresentationChain C C.X) (E : IdealSheaf vk B.K) (m : ℕ),
  IsBallLocalization A B i T N s V C c J' → AppendsBallFamily (A := A) i T V c c' → A.CodimLE (m + 1) → B.F.IsAdmissibleIdeal B.variety E →
  (∀ z ∈ C.X, IsPrincipalAt (pullback B.variety E) z) →
  (∀ z ∈ C.X, ∀ u ∈ B.F.tube {z}, u.v T < 1 → ∃ y ∈ V, Dominates z (y.map (i.restrictScalars vk.integer)) ∧ ∃ f ∈ y,
    (∀ u' ∈ B.F.tube {z}, u'.v (i f) ≤ B.idealNorm E u') ∧ ∃ p, IsBallPresentation i A.boundaryIdeal y ![T] T p ∧ ∃ d, d ≠ 0 ∧
      u.v (coeff d (p.τ (i f))) = B.idealNorm E u) →
  ∀ u ∈ C.tube C.X, c'.CodimLE C.X u m
def DiffNormLeOfBallFamily : Prop := ∀ (A B : LocalizedFrame vk) i T N s V C c J' (c' : PresentationChain C C.X), IsBallLocalization A B i T N s V C c J' →
  AppendsBallFamily (A := A) i T V c c' → ∀ σ, c'.IsStableIdeal C.X σ → ∀ u ∈ C.tube C.X, HasLogCoordinatesAtCenter C σ u → ∀ w, IsRestriction i u w →
  ∀ I, A.F.IsAdmissibleIdeal A.variety I → ∀ n, maxTaylorCoeffNorm A.F s I n w * u.v T ^ n ≤ maxTaylorCoeffNorm C σ (pullback B.variety (pullbackIdeal i A.variety I)) n u
end Desingularization.SemistableReduction.TerminalPresentations.CubeTowers
