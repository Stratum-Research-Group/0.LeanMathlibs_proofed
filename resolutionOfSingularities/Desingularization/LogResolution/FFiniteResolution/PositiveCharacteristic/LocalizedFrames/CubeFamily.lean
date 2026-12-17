import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FFiniteCharPos
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LocalizedFrames.PointwiseInvariants
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates
universe u
variable (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

def ExistsCube : Prop := ∀ (A : LocalizedFrame k) (K' : Type u) [Field K'] [Algebra k K'] (i : A.K →ₐ[k] K') (ι : Type) [Fintype ι]
  (v : ι → K') (N : ι → ℕ), (∀ a, 0 < N a) → AlgebraicIndependent i.fieldRange v →
  IntermediateField.adjoin k (Set.range i ∪ Set.range v) = ⊤ →
  ∃ (j' : ℕ) (F' : TorusVarietyWithBoundary k K' j') (c' : PresentationChain F' F'.X) (pp : BoundaryIdealPrincipal F'), IsCube A ⟨K', j', F', c', pp⟩ i v N

def IsCubeSelfOfEmpty : Prop := ∀ (A : LocalizedFrame k) (ι : Type) [Fintype ι] [IsEmpty ι] (v : ι → A.K) (N : ι → ℕ),
  IsCube A A (AlgHom.id k A.K) v N

def CubeCancellation : Prop := ∀ (A B C : LocalizedFrame k) (i : A.K →ₐ[k] B.K) (h : B.K →ₐ[k] C.K) (ι κ ι' : Type) [Fintype ι]
  [Fintype κ] [Fintype ι'] (e : ι ⊕ κ ≃ ι') (v : ι → B.K) (v' : ι' → C.K) (N' : ι' → ℕ),
  IsCube A B i v (fun a => N' (e (Sum.inl a))) → IsCube A C (h.comp i) v' N' → (∀ a, h (v a) = v' (e (Sum.inl a))) →
  IsCube B C h (fun a => v' (e (Sum.inr a))) (fun a => N' (e (Sum.inr a)))

def CubeProperties : Prop := ∀ (A B : LocalizedFrame k) (i : A.K →ₐ[k] B.K) (ι : Type) [Fintype ι] (v : ι → B.K) (N : ι → ℕ),
  IsCube A B i v N →
  B.effectiveDim = A.effectiveDim ∧ B.rank = A.rank + Fintype.card ι ∧ (∀ m, A.HasCodimLE m → B.HasCodimLE m) ∧
  (∀ J, A.IsStable J → B.IsStable (pullbackIdeal i A.space J)) ∧
  (∀ J, IsCoherentIdeal A.space J → IsCosupportedIn A.space J A.F.π → IsCoherentIdeal B.space (pullbackIdeal i A.space J) ∧ IsCosupportedIn B.space (pullbackIdeal i A.space J) B.F.π) ∧
  (∀ a, B.IsStable (principalIdeal (v a)) ∧ ∀ R' ∈ B.space, v a ∈ monomials B.F.π R') ∧
  (∀ u ∈ B.F.tube B.space, ∃ w ∈ A.F.tube A.space, IsRestriction i u w ∧ B.idealNorm B.F.π u = A.idealNorm A.F.π w ∧
    (∀ J, IsCoherentIdeal A.space J → B.idealNorm (pullbackIdeal i A.space J) u = A.idealNorm J w) ∧
    ∀ s, A.F.IsAdmissibleIdeal A.space s → ∀ y y', IsCenterOnBlowup A.F s w y → IsCenterOnBlowup B.F (pullbackIdeal i A.space s) u y' → Dominates y' (y.map i)) ∧
  (∀ w ∈ A.F.tube A.space, ∀ r : ι → ℝ, (∀ a, A.idealNorm A.F.π w ^ N a ≤ r a ∧ r a ≤ 1) →
    ∃ u ∈ B.F.tube B.space, IsRestriction i u w ∧ ∀ a, u.v (v a) = r a) ∧
  (∀ s V, A.F.IsAdmissibleIdeal A.space s → IsOpenIn V (normalizedBlowup A.space s) → A.F.G.IsCoveredByGradedCharts V → ∀ J', B.F.IsAdmissibleIdeal B.space J' →
    let V' := {z ∈ normalizedBlowup B.space (mulIdeal (pullbackIdeal i A.space s) J') | ∃ y ∈ V, Dominates z (y.map i)};
    IsOpenIn V' (normalizedBlowup B.space (mulIdeal (pullbackIdeal i A.space s) J')) ∧ B.F.G.IsCoveredByGradedCharts V')

def CubePreservesLogRegular : Prop := ∀ (A B : LocalizedFrame k) (i : A.K →ₐ[k] B.K) (ι : Type) [Fintype ι] (v : ι → B.K) (N : ι → ℕ),
  IsCube A B i v N → ∀ s, A.F.IsAdmissibleIdeal A.space s → ∀ u ∈ B.F.tube B.space, ∀ w, IsRestriction i u w → IsLogRegularAtCenter A.F s w →
  IsLogRegularAtCenter B.F (pullbackIdeal i A.space s) u ∧ ∀ J, A.F.IsAdmissibleIdeal A.space J →
    (∀ n, maxDerivNorm B.F (pullbackIdeal i A.space s) (pullbackIdeal i A.space J) n u = maxDerivNorm A.F s J n w) ∧
    ∀ r, 0 ≤ r → r ≤ 1 → ballSup B.F (pullbackIdeal i A.space s) (pullbackIdeal i A.space J) r u = ballSup A.F s J r w

def CubeWeightIdealMonomial : Prop := ∀ (A B : LocalizedFrame k) (i : A.K →ₐ[k] B.K) (μ : B.K) (N : ℕ), IsCubeOneVariable A B i μ N →
  ∀ s, A.F.IsAdmissibleIdeal A.space s → ∀ u ∈ B.F.tube B.space, ∀ w, IsRestriction i u w → IsLogRegularAtCenter A.F s w → ∀ y' R', IsCenterOnBlowup B.F (pullbackIdeal i A.space s) u y' →
  IsLogBlowupPoint B.boundaryIdeal y' R' → ∀ l, IsMonomialIdeal B.boundaryIdeal (weightIdeal i μ l) R'

def WallTorification : Prop := ∀ (A B : LocalizedFrame k) (i : A.K →ₐ[k] B.K) (μ : B.K) (N M : ℕ) (a b : IdealSheaf k A.K) (Ξ : IdealSheaf k B.K),
  IsCubeOneVariable A B i μ N → 0 < M → A.IsStable a → A.IsStable b → B.IsStable Ξ → ∃ (Ξ' : IdealSheaf k B.K) (d : ℕ), 0 < d ∧ B.IsStable Ξ' ∧
    (∀ R'' ∈ normalizedBlowup B.space Ξ', ∃ R' ∈ normalizedBlowup B.space Ξ, Dominates R'' R') ∧
    ∀ R' ∈ normalizedBlowup B.space Ξ, IsOnWall i A.space μ M a b R' →
      integralClosureIdeal R' (pullback B.space Ξ' R') = integralClosureIdeal R' (mulIdeal (powIdeal (pullback B.space Ξ) d) (torificIdeal i μ M) R') ∧
      (IsLogRegular B.boundaryIdeal R' → ∀ R'' ∈ normalizedBlowup B.space Ξ', Dominates R'' R' → IsLogRegular B.boundaryIdeal R'' ∧ IsLogRegular A.boundaryIdeal (R''.comap i))

def ExistsWallQuotient : Prop := ∀ (A B : LocalizedFrame k) (i : A.K →ₐ[k] B.K) (μ : B.K) (N M : ℕ) (a b : IdealSheaf k A.K) (Ξ : IdealSheaf k B.K),
  IsCubeOneVariable A B i μ N → 0 < M → A.IsStable a → A.IsStable b → B.IsStable Ξ → ∃ r, A.IsStable r ∧
    ∀ R' ∈ normalizedBlowup B.space Ξ, IsOnWall i A.space μ M a b R' → R'.comap i ∈ normalizedBlowup A.space r ∧
      IsPrincipalAt (pullback A.space a) (R'.comap i) ∧ IsPrincipalAt (pullback A.space b) (R'.comap i) ∧
      R' ∈ normalizedBlowup B.space (mulIdeal (pullbackIdeal i A.space r) (wallIdeal i A.space μ M a b))

def ExistsLocalization : Prop := ∀ (A : LocalizedFrame k) (J : IdealSheaf k A.K) (V : BirationalSpace k A.K), A.IsStable J → IsOpenIn V (normalizedBlowup A.space J) → V.Nonempty →
  A.F.G.IsCoveredByGradedCharts V → ∃ (F' : TorusVarietyWithBoundary k A.K A.j) (c' : PresentationChain F' F'.X), F'.X = V ∧ IsLocalization A.F F' A.c c' J ∧ BoundaryIdealPrincipal F'

def LocalizationProperties : Prop := ∀ (A : LocalizedFrame k) (J : IdealSheaf k A.K) (F' : TorusVarietyWithBoundary k A.K A.j) (c' : PresentationChain F' F'.X),
  IsLocalization A.F F' A.c c' J →
  F'.tube F'.X = A.F.tube F'.X ∧ F'.tube F'.X ⊆ A.F.tube A.space ∧ F'.normalizedTube = A.F.normalizedTube ∩ F'.tube F'.X ∧
  (∀ R, BirationalSubalgebras.IsLocalSubalgebra R → (∃ z ∈ F'.X, Dominates R z) → pullback F'.X F'.π R = A.boundaryIdeal R ∧ ∀ I, pullback F'.X (pullback A.space I) R = pullback A.space I R) ∧
  (∀ m, A.HasCodimLE m → ∀ w ∈ F'.tube F'.X, c'.HasCodimLE F'.X w m) ∧
  (∀ I, A.F.IsAdmissibleIdeal A.space I → F'.IsAdmissibleIdeal F'.X (pullback A.space I) ∧ (A.IsStable I → c'.IsStableIdeal F'.X (pullback A.space I)) ∧
    ∀ w ∈ F'.tube F'.X, idealNorm F'.X (pullback A.space I) w = A.idealNorm I w ∧
      ∀ R, IsCenterOnBlowup F' (pullback A.space I) w R ↔ IsCenterOnBlowup A.F (mulIdeal I J) w R) ∧
  ∀ I', c'.IsStableIdeal F'.X I' → ∃ (I : IdealSheaf k A.K) (d : ℕ), A.IsStable I ∧ ∀ w ∈ F'.tube F'.X,
    A.idealNorm I w = A.idealNorm J w ^ d * idealNorm F'.X I' w ∧ ∀ R, IsCenterOnBlowup F' I' w R ↔ IsCenterOnBlowup A.F I w R

def DominatesOfCodimZero : Prop := ∀ (A : LocalizedFrame k), A.HasCodimLE 0 → ∀ s J, A.IsStable s → A.IsStable J → ∀ w ∈ A.F.tube A.space, IsLogRegularAtCenter A.F s w → A.IsDominatedAt s J w

variable {k}

structure IsBallLocalization (A B : LocalizedFrame k) (i : A.K →ₐ[k] B.K) (T : B.K) (N : ℕ) (s : IdealSheaf k A.K) (V : BirationalSpace k A.K)
    (C : TorusVarietyWithBoundary k B.K B.j) (c : PresentationChain C C.X) (J' : IdealSheaf k B.K) : Prop where
  cube : IsCubeOneVariable A B i T N
  st : A.IsStable s
  op : IsOpenIn V (normalizedBlowup A.space s)
  inv : A.F.G.IsCoveredByGradedCharts V
  good : ∀ y ∈ V, IsLogRegular A.boundaryIdeal y
  loc : IsLocalization B.F C B.c c J'
  ov : ∀ z ∈ C.X, ∃ y ∈ V, Dominates z (y.map i)

def AppendsBallFamily {A B : LocalizedFrame k} (i : A.K →ₐ[k] B.K) (T : B.K) (V : BirationalSpace k A.K) {C : TorusVarietyWithBoundary k B.K B.j}
    (c c' : PresentationChain C C.X) : Prop :=
  ∃ m : PresentationFamily C.X, c'.M = c.M ++ [m] ∧ ∀ z ∈ C.X, ∀ p ∈ m.presentationsAt z, IsBallPresentationAt i A.boundaryIdeal V ![T] T z p

variable (k)

def ExistsBallAppend : Prop := ∀ (A B : LocalizedFrame k) i T N s V C c J', IsBallLocalization A B i T N s V C c J' →
  (∀ z ∈ C.X, ∀ y ∈ V, Dominates z (y.map i) → ∀ p, IsBallPresentation i A.boundaryIdeal y ![T] T p → ∀ u ∈ B.F.tube {z},
    ∀ R₀ ∈ B.space, Dominates z R₀ → ∀ f ∈ J' R₀, Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.gaussNorm u (p.τ f) ≤ B.idealNorm J' u) →
  (∀ z ∈ C.X, IsUnitIn z T → IsLogRegular B.boundaryIdeal z ∧ ∃ u ∈ B.F.tube B.space, ∃ y', u.HasCenterOn z ∧ IsCenterOnBlowup B.F (pullbackIdeal i A.space s) u y' ∧
    IsLogBlowupPoint B.boundaryIdeal y' z) → ∃ c' : PresentationChain C C.X, AppendsBallFamily (A := A) i T V c c'

def BallAppendCodimBound : Prop := ∀ (A B : LocalizedFrame k) i T N s V C c J' (c' : PresentationChain C C.X) (E : IdealSheaf k B.K) (m : ℕ),
  IsBallLocalization A B i T N s V C c J' → AppendsBallFamily (A := A) i T V c c' → A.HasCodimLE (m + 1) → B.F.IsAdmissibleIdeal B.space E →
  (∀ z ∈ C.X, IsPrincipalAt (pullback B.space E) z) →
  (∀ z ∈ C.X, ∀ u ∈ B.F.tube {z}, u.v T < 1 → ∃ y ∈ V, Dominates z (y.map i) ∧ ∃ f ∈ y,
    (∀ u' ∈ B.F.tube {z}, u'.v (i f) ≤ B.idealNorm E u') ∧ ∃ p, IsBallPresentation i A.boundaryIdeal y ![T] T p ∧ ∃ d, d ≠ 0 ∧
      u.v (coeff d (p.τ (i f))) = B.idealNorm E u) →
  ∀ u ∈ C.tube C.X, c'.HasCodimLE C.X u m

def BallAppendHasseNormLe : Prop := ∀ (A B : LocalizedFrame k) i T N s V C c J' (c' : PresentationChain C C.X), IsBallLocalization A B i T N s V C c J' →
  AppendsBallFamily (A := A) i T V c c' → ∀ σ, c'.IsStableIdeal C.X σ → ∀ u ∈ C.tube C.X, IsLogRegularAtCenter C σ u → ∀ w, IsRestriction i u w →
  ∀ I, A.F.IsAdmissibleIdeal A.space I → ∀ n, maxDerivNorm A.F s I n w * u.v T ^ n ≤ maxDerivNorm C σ (pullback B.space (pullbackIdeal i A.space I)) n u

end Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
