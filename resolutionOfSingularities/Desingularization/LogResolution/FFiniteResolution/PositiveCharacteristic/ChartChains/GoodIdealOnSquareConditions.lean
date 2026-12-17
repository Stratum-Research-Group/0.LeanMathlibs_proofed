import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FFiniteCharPos
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.InvariantBalls.CellDecomposition
open scoped BigOperators
open MvPowerSeries

namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.GoodIdealOnSquareExists
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u
variable (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

def GaussPointsOfSquare : Prop := ∀ (A₀ Ac AU B : LocalizedFrame k) (ι υ : Type) [Fintype ι] [Fintype υ] (ic : A₀.K →ₐ[k] Ac.K) (μ : ι → Ac.K)
  (iU : A₀.K →ₐ[k] AU.K) (u : υ → AU.K) (N : υ → ℕ) (jc : Ac.K →ₐ[k] B.K) (jU : AU.K →ₐ[k] B.K) (c : υ → ℝ)
  (r : ι → ℝ) (η : A₀.Point) (η' : AU.Point) (ζ : B.Point), IsCube A₀ Ac ic μ (fun _ => 1) → CubeSquare A₀ Ac AU B ic μ iU u N jc jU →
  η ∈ A₀.F.normalizedTube → (∀ a, Real.exp (-(N a : ℝ)) < c a ∧ c a < 1) → (∀ b, Real.exp (-1) < r b ∧ r b < 1) →
  IsGaussExtension iU u c η η' → IsGaussExtension (jc.comp ic) (Sum.elim (fun b => jc (μ b)) fun a => jU (u a)) (Sum.elim r c) η ζ →
  η' ∈ AU.F.tube AU.space ∧ ζ ∈ B.F.tube B.space ∧ IsGaussExtension jU (fun b => jc (μ b)) r η' ζ ∧
  ∃ ζ' : Ac.Point, ζ' ∈ Ac.F.tube Ac.space ∧ IsGaussExtension ic μ r η ζ' ∧ IsGaussExtension jc (fun a => jU (u a)) c ζ' ζ

def MonomialsMapToCube : Prop := ∀ (A B : LocalizedFrame k) (i : A.K →ₐ[k] B.K) (ι : Type) [Fintype ι] (v : ι → B.K) (N : ι → ℕ),
  IsCube A B i v N → ∀ y' : Subalgebra k B.K, IsLocalSubalgebra y' → (∃ R' ∈ B.space, Dominates y' R') →
  (∀ a, v a ∈ monomials B.boundaryIdeal y') ∧ ∀ y : Subalgebra k A.K, IsLocalSubalgebra y → (∃ R ∈ A.space, Dominates y R) → Dominates y' (y.map i) →
    (∀ m ∈ monomials A.boundaryIdeal y, i m ∈ monomials B.boundaryIdeal y') ∧ ∀ p, A.boundaryIdeal y = spanIn y {p} → B.boundaryIdeal y' = spanIn y' {i p}

def IntegralClosureMul : Prop := ∀ {K : Type u} [Field K] [Algebra k K] (R : Subalgebra k K) (I J T U : Set K), IsPoint R →
  Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal R I = Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal R T → Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal R J = Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal R U →
  Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal R {f | ∃ a ∈ spanIn R I, ∃ b ∈ spanIn R J, f = a * b} = Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal R {f | ∃ a ∈ T, ∃ b ∈ U, f = a * b}

def PrincipalPullbackToCube : Prop := ∀ (A₀ Ac AU B : LocalizedFrame k) (ι υ : Type) [Fintype ι] [Fintype υ] (ic : A₀.K →ₐ[k] Ac.K) (μ : ι → Ac.K)
  (iU : A₀.K →ₐ[k] AU.K) (u : υ → AU.K) (N : υ → ℕ) (jc : Ac.K →ₐ[k] B.K) (jU : AU.K →ₐ[k] B.K),
  CubeSquare A₀ Ac AU B ic μ iU u N jc jU → ∀ J : IdealSheaf k A₀.K, A₀.IsStable J → ∀ (z : Subalgebra k AU.K) (y' : Subalgebra k B.K),
  IsLocalSubalgebra z → (∃ R ∈ AU.space, Dominates z R) → IsPoint y' → (∃ R' ∈ B.space, Dominates y' R') → Dominates y' (z.map jU) →
  IsPrincipalAt (pullback AU.space (pullbackIdeal iU A₀.space J)) z → IsPrincipalAt (pullback B.space (pullbackIdeal (jc.comp ic) A₀.space J)) y'

def IntegralClosureMonomialOnSquare : Prop := ∀ (A₀ Ac AU B : LocalizedFrame k) (ι υ : Type) [Fintype ι] [Fintype υ] (ic : A₀.K →ₐ[k] Ac.K) (μ : ι → Ac.K)
  (iU : A₀.K →ₐ[k] AU.K) (u : υ → AU.K) (N : υ → ℕ) (jc : Ac.K →ₐ[k] B.K) (jU : AU.K →ₐ[k] B.K)
  (Ξ₁ : IdealSheaf k Ac.K) (S : Finset (ι → ℕ)) (J : (ι → ℕ) → IdealSheaf k A₀.K) (n : ℕ) (z : Subalgebra k AU.K),
  IsCube A₀ Ac ic μ (fun _ => 1) → CubeSquare A₀ Ac AU B ic μ iU u N jc jU → Ac.IsStable Ξ₁ → (∀ d, A₀.IsStable (J d)) →
  (∀ R ∈ Ac.space, Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal R (monomialIdealSum A₀ Ac ic μ S J R) = Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal R (mulIdeal Ξ₁ (principalIdeal ((∏ b, μ b) ^ n)) R)) →
  IsLocalSubalgebra z → (∃ R ∈ AU.space, Dominates z R) → (∀ d ∈ S, IsPrincipalAt (pullback AU.space (pullbackIdeal iU A₀.space (J d))) z) →
  ∃ P : IdealSheaf k B.K, B.IsStable P ∧
    (∀ y', IsLocalSubalgebra y' → (∃ R' ∈ B.space, Dominates y' R') → pullback B.space P y' = spanIn y' {jc ((∏ b, μ b) ^ n)}) ∧
    ∀ y', IsPoint y' → (∃ R' ∈ B.space, Dominates y' R') → Dominates y' (z.map jU) →
      ∃ T ⊆ monomials B.boundaryIdeal y', Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal y' (pullback B.space (mulIdeal (pullbackIdeal jc Ac.space Ξ₁) P) y') = Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal y' T

def ExistsTranslationBallAtCubeCenter : Prop := ∀ (Ac B : LocalizedFrame k) (υ : Type) [Fintype υ] (jc : Ac.K →ₐ[k] B.K) (v : υ → B.K) (N : υ → ℕ),
  IsCube Ac B jc v N → ∀ (Ξ₁ : IdealSheaf k Ac.K) (ζ' η₀ : Ac.Point) (ζ : B.Point) (C : LogRegularLocalRing η₀) (y : Subalgebra k B.K), Ac.IsStable Ξ₁ →
  ζ' ∈ Ac.F.tube Ac.space → ζ ∈ B.F.tube B.space → IsRestriction jc ζ ζ' → IsCenterOnBlowup Ac.F Ξ₁ ζ' C.R →
  radicalIn C.R (Ac.boundaryIdeal C.R) = radicalIn C.R {∏ i, C.x i} → IsCenterOnBlowup B.F (pullbackIdeal jc Ac.space Ξ₁) ζ y →
  IsLogRegular B.boundaryIdeal y ∧ ∃ q : PowerSeriesHom k B.K (C.CoordinateIndex ⊕ υ),
    IsTranslationBall k q (Sum.elim (fun l => jc (C.coord l)) v) (Sum.elim C.isLogCoord fun _ => true) ∧ Preserves q y ∧
    (∀ m ∈ monomials B.boundaryIdeal y, IsUnitMultiple y q m) ∧
    ∀ i, if Sum.elim C.isLogCoord (fun _ => true) i then
      ∃ m ∈ monomials B.boundaryIdeal y, ∃ m' ∈ monomials B.boundaryIdeal y, Sum.elim (fun l => jc (C.coord l)) v i = m / m'
    else Sum.elim (fun l => jc (C.coord l)) v i ∈ y

def TorusPreservesStableModelPoints : Prop := ∀ (A B : LocalizedFrame k) (i : A.K →ₐ[k] B.K) (ι : Type) [Fintype ι] [DecidableEq ι] (v : ι → B.K) (N : ι → ℕ),
  IsCube A B i v N → ∀ (W : IdealSheaf k B.K) (x : Subalgebra k B.K) (a : ι) (θ : PowerSeriesHom k B.K Unit), B.IsStable W → x ∈ normalizedBlowup B.space W →
  (∀ f, θ (i f) = C (i f)) → (∀ b, θ (v b) = if b = a then C (v b) * (1 + X ()) else C (v b)) →
  Preserves θ x ∧ ∀ m ∈ monomials B.boundaryIdeal x, IsUnitMultiple x θ m

def LogBlowupPreservedByScalingMove : Prop := ∀ (A B : LocalizedFrame k) (i : A.K →ₐ[k] B.K) (ι : Type) [Fintype ι] (v : ι → B.K) (N : ι → ℕ),
  IsCube A B i v N → ∀ (I : IdealSheaf k A.K) (W : IdealSheaf k B.K) (w : A.Point) (ζ : B.Point) (z : Subalgebra k A.K)
  (y₀ x : Subalgebra k B.K) (σ : Type) [Finite σ] (τ : PowerSeriesHom k B.K σ), A.IsStable I → B.IsStable W → w ∈ A.F.tube A.space →
  ζ ∈ B.F.tube B.space → IsRestriction i ζ w → IsCenterOnBlowup A.F I w z → IsCenterOnBlowup B.F (pullbackIdeal i A.space I) ζ y₀ → IsCenterOnBlowup B.F W ζ x → IsLogBlowupPoint B.boundaryIdeal y₀ x →
  IsConstantCoeffSection τ → Preserves τ (z.map i) → (∀ m ∈ monomials A.boundaryIdeal z, IsUnitMultiple (z.map i) τ (i m)) → (∀ b, IsUnitMultiple (z.map i) τ (v b)) →
  Preserves τ x ∧ ∀ m ∈ monomials B.boundaryIdeal x, IsUnitMultiple x τ m

def ComplementVarsIndependent : Prop := ∀ (A₀ Ac AU : LocalizedFrame k) (ι υ : Type) [Fintype ι] [Fintype υ] (ic : A₀.K →ₐ[k] Ac.K) (μ : ι → Ac.K)
  (iU : A₀.K →ₐ[k] AU.K) (u : υ → AU.K) (N : υ → ℕ) (cp : ι ↪ υ) (κ : Ac.K →ₐ[k] AU.K),
  IsCube A₀ Ac ic μ (fun _ => 1) → IsCube A₀ AU iU u N → (∀ f, κ (ic f) = iU f) → (∀ b, κ (μ b) = u (cp b)) →
  IsPureTranscendentalBy κ (fun a : {a // a ∉ Set.range cp} => u a)

def LogBlowupLiftsToCube : Prop := ∀ (A B : LocalizedFrame k) (i : A.K →ₐ[k] B.K) (ι : Type) [Fintype ι] (v : ι → B.K) (N : ι → ℕ),
  IsCube A B i v N → ∀ (s s' : IdealSheaf k A.K) (w : A.Point) (ζ : B.Point) (R S : Subalgebra k A.K) (R' S' : Subalgebra k B.K),
  A.IsStable s → A.IsStable s' → w ∈ A.F.tube A.space → ζ ∈ B.F.tube B.space → IsRestriction i ζ w → IsCenterOnBlowup A.F s w R → IsCenterOnBlowup A.F s' w S →
  IsLogRegular A.boundaryIdeal R → IsLogBlowupPoint A.boundaryIdeal R S → IsCenterOnBlowup B.F (pullbackIdeal i A.space s) ζ R' → IsCenterOnBlowup B.F (pullbackIdeal i A.space s') ζ S' → IsLogBlowupPoint B.boundaryIdeal R' S'

end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.GoodIdealOnSquareExists
