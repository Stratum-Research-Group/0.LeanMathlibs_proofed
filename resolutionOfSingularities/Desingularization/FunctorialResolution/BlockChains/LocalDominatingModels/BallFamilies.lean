import Desingularization.SemistableReduction.LocalDominatingModels.BallFamilies
import Desingularization.FunctorialResolution.BlockChains.LocalDominatingModels.LogBlowupPoints
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.Cubes
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses
universe u
variable (k : Type u) [Field k] [Desingularization.PerfectBaseField k]

def _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsCube : Prop := ∀ (A : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k) (K' : Type u) [Field K'] [Algebra k K'] (i : A.K →ₐ[k] K') (ι : Type) [Fintype ι]
  (v : ι → K') (N : ι → ℕ), (∀ a, 0 < N a) → AlgebraicIndependent i.fieldRange v →
  IntermediateField.adjoin k (Set.range i ∪ Set.range v) = ⊤ →
  ∃ (j' : ℕ) (F' : Desingularization.LogRegularModels.TorusInvariantPair k K' j') (c' : _root_.Desingularization.FunctorialResolution.BlockChains.BallPresentations.PresentationChain F' F'.X) (pp : IsPrincipalUniformizer F'), _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.IsCube A ⟨K', j', F', c', pp⟩ i v N
def _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.CubeOfEmpty : Prop := ∀ (A : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k) (ι : Type) [Fintype ι] [IsEmpty ι] (v : ι → A.K) (N : ι → ℕ),
  _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.IsCube A A (AlgHom.id k A.K) v N
def _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.IsCubeOfComp : Prop := ∀ (A B C : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k) (i : A.K →ₐ[k] B.K) (h : B.K →ₐ[k] C.K) (ι κ ι' : Type) [Fintype ι]
  [Fintype κ] [Fintype ι'] (e : ι ⊕ κ ≃ ι') (v : ι → B.K) (v' : ι' → C.K) (N' : ι' → ℕ),
  _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.IsCube A B i v (fun a => N' (e (Sum.inl a))) → _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.IsCube A C (h.comp i) v' N' → (∀ a, h (v a) = v' (e (Sum.inl a))) →
  _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.IsCube B C h (fun a => v' (e (Sum.inr a))) (fun a => N' (e (Sum.inr a)))
def _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.CubeProperties : Prop := ∀ (A B : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k) (i : A.K →ₐ[k] B.K) (ι : Type) [Fintype ι] (v : ι → B.K) (N : ι → ℕ),
  _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.IsCube A B i v N →
  B.effectiveDim = A.effectiveDim ∧ B.rank = A.rank + Fintype.card ι ∧ (∀ m, A.CodimLE m → B.CodimLE m) ∧
  (∀ J, A.IsStable J → B.IsStable (pullAlong i A.space J)) ∧
  (∀ J, Desingularization.LogRegularModels.IsCoherentIdeal A.space J → Desingularization.LogRegularModels.IsCosupportedIn A.space J A.F.π → Desingularization.LogRegularModels.IsCoherentIdeal B.space (pullAlong i A.space J) ∧ Desingularization.LogRegularModels.IsCosupportedIn B.space (pullAlong i A.space J) B.F.π) ∧
  (∀ a, B.IsStable (principalIdeal (v a)) ∧ ∀ R' ∈ B.space, v a ∈ Desingularization.LogRegularModels.monomials B.F.π R') ∧
  (∀ u ∈ B.F.tube B.space, ∃ w ∈ A.F.tube A.space, IsRestriction i u w ∧ B.idealNorm B.F.π u = A.idealNorm A.F.π w ∧
    (∀ J, Desingularization.LogRegularModels.IsCoherentIdeal A.space J → B.idealNorm (pullAlong i A.space J) u = A.idealNorm J w) ∧
    ∀ s, A.F.IsAdmissibleIdeal A.space s → ∀ y y', IsCenterOnNormalizedBlowup A.F s w y → IsCenterOnNormalizedBlowup B.F (pullAlong i A.space s) u y' → Desingularization.LogRegularModels.Dominates y' (y.map i)) ∧
  (∀ w ∈ A.F.tube A.space, ∀ r : ι → ℝ, (∀ a, A.idealNorm A.F.π w ^ N a ≤ r a ∧ r a ≤ 1) →
    ∃ u ∈ B.F.tube B.space, IsRestriction i u w ∧ ∀ a, u.v (v a) = r a) ∧
  (∀ s V, A.F.IsAdmissibleIdeal A.space s → Desingularization.LogRegularModels.IsOpenSubspace V (Desingularization.LogRegularModels.normalizedBlowup A.space s) → A.F.G.IsCoveredByInvariantCharts V → ∀ J', B.F.IsAdmissibleIdeal B.space J' →
    let V' := {z ∈ Desingularization.LogRegularModels.normalizedBlowup B.space (mulIdeal (pullAlong i A.space s) J') | ∃ y ∈ V, Desingularization.LogRegularModels.Dominates z (y.map i)};
    Desingularization.LogRegularModels.IsOpenSubspace V' (Desingularization.LogRegularModels.normalizedBlowup B.space (mulIdeal (pullAlong i A.space s) J')) ∧ B.F.G.IsCoveredByInvariantCharts V')
def _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.CubePreservesGood : Prop := ∀ (A B : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k) (i : A.K →ₐ[k] B.K) (ι : Type) [Fintype ι] (v : ι → B.K) (N : ι → ℕ),
  _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.IsCube A B i v N → ∀ s, A.F.IsAdmissibleIdeal A.space s → ∀ u ∈ B.F.tube B.space, ∀ w, IsRestriction i u w → IsLogRegularAtCenterOnBlowup A.F s w →
  IsLogRegularAtCenterOnBlowup B.F (pullAlong i A.space s) u ∧ ∀ J, A.F.IsAdmissibleIdeal A.space J →
    (∀ n, maxDerivNorm B.F (pullAlong i A.space s) (pullAlong i A.space J) n u = maxDerivNorm A.F s J n w) ∧
    ∀ r, 0 ≤ r → r ≤ 1 → ballSup B.F (pullAlong i A.space s) (pullAlong i A.space J) r u = ballSup A.F s J r w
def _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.TorusWeightIsMonomial : Prop := ∀ (A B : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k) (i : A.K →ₐ[k] B.K) (μ : B.K) (N : ℕ), _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.IsOneVariableCube A B i μ N →
  ∀ s, A.F.IsAdmissibleIdeal A.space s → ∀ u ∈ B.F.tube B.space, ∀ w, IsRestriction i u w → IsLogRegularAtCenterOnBlowup A.F s w → ∀ y' R', IsCenterOnNormalizedBlowup B.F (pullAlong i A.space s) u y' →
  IsLogBlowupPoint B.uniformizerIdeal y' R' → ∀ l, Desingularization.LogRegularModels.IsMonomialIdeal B.uniformizerIdeal (weightIdeal i μ l) R'
def _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsWallTorification : Prop := ∀ (A B : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k) (i : A.K →ₐ[k] B.K) (μ : B.K) (N M : ℕ) (a b : Desingularization.LogRegularModels.IdealSheaf k A.K) (Ξ : Desingularization.LogRegularModels.IdealSheaf k B.K),
  _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.IsOneVariableCube A B i μ N → 0 < M → A.IsStable a → A.IsStable b → B.IsStable Ξ → ∃ (Ξ' : Desingularization.LogRegularModels.IdealSheaf k B.K) (d : ℕ), 0 < d ∧ B.IsStable Ξ' ∧
    (∀ R'' ∈ Desingularization.LogRegularModels.normalizedBlowup B.space Ξ', ∃ R' ∈ Desingularization.LogRegularModels.normalizedBlowup B.space Ξ, Desingularization.LogRegularModels.Dominates R'' R') ∧
    ∀ R' ∈ Desingularization.LogRegularModels.normalizedBlowup B.space Ξ, IsOnWall i A.space μ M a b R' →
      Desingularization.LogRegularModels.integralClosureIdeal R' (Desingularization.LogRegularModels.pullback B.space Ξ' R') = Desingularization.LogRegularModels.integralClosureIdeal R' (mulIdeal (powIdeal (Desingularization.LogRegularModels.pullback B.space Ξ) d) (torificIdeal i μ M) R') ∧
      (Desingularization.LogRegularModels.IsLogRegular B.uniformizerIdeal R' → ∀ R'' ∈ Desingularization.LogRegularModels.normalizedBlowup B.space Ξ', Desingularization.LogRegularModels.Dominates R'' R' → Desingularization.LogRegularModels.IsLogRegular B.uniformizerIdeal R'' ∧ Desingularization.LogRegularModels.IsLogRegular A.uniformizerIdeal (R''.comap i))
def _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsWallQuotient : Prop := ∀ (A B : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k) (i : A.K →ₐ[k] B.K) (μ : B.K) (N M : ℕ) (a b : Desingularization.LogRegularModels.IdealSheaf k A.K) (Ξ : Desingularization.LogRegularModels.IdealSheaf k B.K),
  _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.IsOneVariableCube A B i μ N → 0 < M → A.IsStable a → A.IsStable b → B.IsStable Ξ → ∃ r, A.IsStable r ∧
    ∀ R' ∈ Desingularization.LogRegularModels.normalizedBlowup B.space Ξ, IsOnWall i A.space μ M a b R' → R'.comap i ∈ Desingularization.LogRegularModels.normalizedBlowup A.space r ∧
      IsPrincipalAt (Desingularization.LogRegularModels.pullback A.space a) (R'.comap i) ∧ IsPrincipalAt (Desingularization.LogRegularModels.pullback A.space b) (R'.comap i) ∧
      R' ∈ Desingularization.LogRegularModels.normalizedBlowup B.space (mulIdeal (pullAlong i A.space r) (wallIdeal i A.space μ M a b))

def _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsLocalization : Prop := ∀ (A : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k) (J : Desingularization.LogRegularModels.IdealSheaf k A.K) (V : Desingularization.LogRegularModels.Model k A.K), A.IsStable J → Desingularization.LogRegularModels.IsOpenSubspace V (Desingularization.LogRegularModels.normalizedBlowup A.space J) → V.Nonempty →
  A.F.G.IsCoveredByInvariantCharts V → ∃ (F' : Desingularization.LogRegularModels.TorusInvariantPair k A.K A.j) (c' : _root_.Desingularization.FunctorialResolution.BlockChains.BallPresentations.PresentationChain F' F'.X), F'.X = V ∧ _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.IsFrameLocalization A.F F' A.c c' J ∧ IsPrincipalUniformizer F'
def _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizationProperties : Prop := ∀ (A : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k) (J : Desingularization.LogRegularModels.IdealSheaf k A.K) (F' : Desingularization.LogRegularModels.TorusInvariantPair k A.K A.j) (c' : _root_.Desingularization.FunctorialResolution.BlockChains.BallPresentations.PresentationChain F' F'.X),
  _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.IsFrameLocalization A.F F' A.c c' J →
  F'.tube F'.X = A.F.tube F'.X ∧ F'.tube F'.X ⊆ A.F.tube A.space ∧ F'.link = A.F.link ∩ F'.tube F'.X ∧
  (∀ R, BirationalAlgebra.IsLocalSubalgebra R → (∃ z ∈ F'.X, Desingularization.LogRegularModels.Dominates R z) → Desingularization.LogRegularModels.pullback F'.X F'.π R = A.uniformizerIdeal R ∧ ∀ I, Desingularization.LogRegularModels.pullback F'.X (Desingularization.LogRegularModels.pullback A.space I) R = Desingularization.LogRegularModels.pullback A.space I R) ∧
  (∀ m, A.CodimLE m → ∀ w ∈ F'.tube F'.X, c'.CodimLE F'.X w m) ∧
  (∀ I, A.F.IsAdmissibleIdeal A.space I → F'.IsAdmissibleIdeal F'.X (Desingularization.LogRegularModels.pullback A.space I) ∧ (A.IsStable I → c'.IsStable F'.X (Desingularization.LogRegularModels.pullback A.space I)) ∧
    ∀ w ∈ F'.tube F'.X, Desingularization.LogRegularModels.idealNorm F'.X (Desingularization.LogRegularModels.pullback A.space I) w = A.idealNorm I w ∧
      ∀ R, IsCenterOnNormalizedBlowup F' (Desingularization.LogRegularModels.pullback A.space I) w R ↔ IsCenterOnNormalizedBlowup A.F (mulIdeal I J) w R) ∧
  ∀ I', c'.IsStable F'.X I' → ∃ (I : Desingularization.LogRegularModels.IdealSheaf k A.K) (d : ℕ), A.IsStable I ∧ ∀ w ∈ F'.tube F'.X,
    A.idealNorm I w = A.idealNorm J w ^ d * Desingularization.LogRegularModels.idealNorm F'.X I' w ∧ ∀ R, IsCenterOnNormalizedBlowup F' I' w R ↔ IsCenterOnNormalizedBlowup A.F I w R
def _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.DetectsOfCodimZero : Prop := ∀ (A : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k), A.CodimLE 0 → ∀ s J, A.IsStable s → A.IsStable J → ∀ w ∈ A.F.tube A.space, IsLogRegularAtCenterOnBlowup A.F s w → A.ModelBoundsTaylorNorm s J w

variable {k}
structure _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.IsBallLocalization (A B : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k) (i : A.K →ₐ[k] B.K) (T : B.K) (N : ℕ) (s : Desingularization.LogRegularModels.IdealSheaf k A.K) (V : Desingularization.LogRegularModels.Model k A.K)
    (C : Desingularization.LogRegularModels.TorusInvariantPair k B.K B.j) (c : _root_.Desingularization.FunctorialResolution.BlockChains.BallPresentations.PresentationChain C C.X) (J' : Desingularization.LogRegularModels.IdealSheaf k B.K) : Prop where
  cube : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.IsOneVariableCube A B i T N
  st : A.IsStable s
  op : Desingularization.LogRegularModels.IsOpenSubspace V (Desingularization.LogRegularModels.normalizedBlowup A.space s)
  inv : A.F.G.IsCoveredByInvariantCharts V
  good : ∀ y ∈ V, Desingularization.LogRegularModels.IsLogRegular A.uniformizerIdeal y
  loc : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.IsFrameLocalization B.F C B.c c J'
  ov : ∀ z ∈ C.X, ∃ y ∈ V, Desingularization.LogRegularModels.Dominates z (y.map i)
def _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.AppendsBallFamily {A B : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k} (i : A.K →ₐ[k] B.K) (T : B.K) (V : Desingularization.LogRegularModels.Model k A.K) {C : Desingularization.LogRegularModels.TorusInvariantPair k B.K B.j}
    (c c' : _root_.Desingularization.FunctorialResolution.BlockChains.BallPresentations.PresentationChain C C.X) : Prop :=
  ∃ m : PresentationFamily C.X, c'.M = c.M ++ [m] ∧ ∀ z ∈ C.X, ∀ p ∈ m.presentationsAt z, IsBallPresentationAt i A.uniformizerIdeal V ![T] T z p
variable (k)
def _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsBallFamilyExtension : Prop := ∀ (A B : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k) i T N s V C c J', _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.IsBallLocalization A B i T N s V C c J' →
  (∀ z ∈ C.X, ∀ y ∈ V, Desingularization.LogRegularModels.Dominates z (y.map i) → ∀ p, IsBallPresentation i A.uniformizerIdeal y ![T] T p → ∀ u ∈ B.F.tube {z},
    ∀ R₀ ∈ B.space, Desingularization.LogRegularModels.Dominates z R₀ → ∀ f ∈ J' R₀, Desingularization.SemistableReduction.BallPresentations.gaussNorm u (p.τ f) ≤ B.idealNorm J' u) →
  (∀ z ∈ C.X, Desingularization.LogRegularModels.IsUnitIn z T → Desingularization.LogRegularModels.IsLogRegular B.uniformizerIdeal z) → ∃ c' : _root_.Desingularization.FunctorialResolution.BlockChains.BallPresentations.PresentationChain C C.X, _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.AppendsBallFamily (A := A) i T V c c'
def _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.BallFamilyCodimLE : Prop := ∀ (A B : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k) i T N s V C c J' (c' : _root_.Desingularization.FunctorialResolution.BlockChains.BallPresentations.PresentationChain C C.X) (E : Desingularization.LogRegularModels.IdealSheaf k B.K) (m : ℕ),
  _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.IsBallLocalization A B i T N s V C c J' → _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.AppendsBallFamily (A := A) i T V c c' → A.CodimLE (m + 1) → B.F.IsAdmissibleIdeal B.space E →
  (∀ z ∈ C.X, IsPrincipalAt (Desingularization.LogRegularModels.pullback B.space E) z) →
  (∀ z ∈ C.X, ∀ u ∈ B.F.tube {z}, u.v T < 1 → ∃ y ∈ V, Desingularization.LogRegularModels.Dominates z (y.map i) ∧ ∃ f ∈ y,
    (∀ u' ∈ B.F.tube {z}, u'.v (i f) ≤ B.idealNorm E u') ∧ ∃ p, IsBallPresentation i A.uniformizerIdeal y ![T] T p ∧ ∃ d, d ≠ 0 ∧
      u.v (coeff d (p.τ (i f))) = B.idealNorm E u) →
  ∀ u ∈ C.tube C.X, c'.CodimLE C.X u m
def _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.BallFamilyHasseNormLE : Prop := ∀ (A B : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k) i T N s V C c J' (c' : _root_.Desingularization.FunctorialResolution.BlockChains.BallPresentations.PresentationChain C C.X), _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.IsBallLocalization A B i T N s V C c J' →
  _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.AppendsBallFamily (A := A) i T V c c' → ∀ σ, c'.IsStable C.X σ → ∀ u ∈ C.tube C.X, IsLogRegularAtCenterOnBlowup C σ u → ∀ w, IsRestriction i u w →
  ∀ I, A.F.IsAdmissibleIdeal A.space I → ∀ n, maxDerivNorm A.F s I n w * u.v T ^ n ≤ maxDerivNorm C σ (Desingularization.LogRegularModels.pullback B.space (pullAlong i A.space I)) n u
end Desingularization.SemistableReduction.Cubes
