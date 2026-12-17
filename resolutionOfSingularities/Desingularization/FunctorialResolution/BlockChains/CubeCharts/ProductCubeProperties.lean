import Desingularization.SemistableReduction.CubeCharts.ProductCubeProperties
import Desingularization.FunctorialResolution.BlockChains.PolydiscInvariance.CubeCellDecomposition
open scoped BigOperators
open MvPowerSeries

namespace Desingularization.SemistableReduction.CubeTranslations.ExistsGoodModelOnProductCube
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.Cubes
universe u
variable (k : Type u) [Field k] [Desingularization.PerfectBaseField k]

def _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.ExistsGoodModelOnProductCube.GaussPointsOfSquare : Prop := ∀ (A₀ Ac AU B : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k) (ι υ : Type) [Fintype ι] [Fintype υ] (ic : A₀.K →ₐ[k] Ac.K) (μ : ι → Ac.K)
  (iU : A₀.K →ₐ[k] AU.K) (u : υ → AU.K) (N : υ → ℕ) (jc : Ac.K →ₐ[k] B.K) (jU : AU.K →ₐ[k] B.K) (c : υ → ℝ)
  (r : ι → ℝ) (η : A₀.Point) (η' : AU.Point) (ζ : B.Point), _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.IsCube A₀ Ac ic μ (fun _ => 1) → _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.CubeSquare A₀ Ac AU B ic μ iU u N jc jU →
  η ∈ A₀.F.link → (∀ a, Real.exp (-(N a : ℝ)) < c a ∧ c a < 1) → (∀ b, Real.exp (-1) < r b ∧ r b < 1) →
  IsGaussExtension iU u c η η' → IsGaussExtension (jc.comp ic) (Sum.elim (fun b => jc (μ b)) fun a => jU (u a)) (Sum.elim r c) η ζ →
  η' ∈ AU.F.tube AU.space ∧ ζ ∈ B.F.tube B.space ∧ IsGaussExtension jU (fun b => jc (μ b)) r η' ζ ∧
  ∃ ζ' : Ac.Point, ζ' ∈ Ac.F.tube Ac.space ∧ IsGaussExtension ic μ r η ζ' ∧ IsGaussExtension jc (fun a => jU (u a)) c ζ' ζ

def _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.ExistsGoodModelOnProductCube.MonomialsMapUnderCube : Prop := ∀ (A B : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k) (i : A.K →ₐ[k] B.K) (ι : Type) [Fintype ι] (v : ι → B.K) (N : ι → ℕ),
  _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.IsCube A B i v N → ∀ y' : Subalgebra k B.K, IsLocalSubalgebra y' → (∃ R' ∈ B.space, Desingularization.LogRegularModels.Dominates y' R') →
  (∀ a, v a ∈ Desingularization.LogRegularModels.monomials B.uniformizerIdeal y') ∧ ∀ y : Subalgebra k A.K, IsLocalSubalgebra y → (∃ R ∈ A.space, Desingularization.LogRegularModels.Dominates y R) → Desingularization.LogRegularModels.Dominates y' (y.map i) →
    (∀ m ∈ Desingularization.LogRegularModels.monomials A.uniformizerIdeal y, i m ∈ Desingularization.LogRegularModels.monomials B.uniformizerIdeal y') ∧ ∀ p, A.uniformizerIdeal y = Desingularization.LogRegularModels.spanIn y {p} → B.uniformizerIdeal y' = Desingularization.LogRegularModels.spanIn y' {i p}

def _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.ExistsGoodModelOnProductCube.IsPrincipalAtPullbackCube : Prop := ∀ (A₀ Ac AU B : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k) (ι υ : Type) [Fintype ι] [Fintype υ] (ic : A₀.K →ₐ[k] Ac.K) (μ : ι → Ac.K)
  (iU : A₀.K →ₐ[k] AU.K) (u : υ → AU.K) (N : υ → ℕ) (jc : Ac.K →ₐ[k] B.K) (jU : AU.K →ₐ[k] B.K),
  _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.CubeSquare A₀ Ac AU B ic μ iU u N jc jU → ∀ J : Desingularization.LogRegularModels.IdealSheaf k A₀.K, A₀.IsStable J → ∀ (z : Subalgebra k AU.K) (y' : Subalgebra k B.K),
  IsLocalSubalgebra z → (∃ R ∈ AU.space, Desingularization.LogRegularModels.Dominates z R) → IsPoint y' → (∃ R' ∈ B.space, Desingularization.LogRegularModels.Dominates y' R') → Desingularization.LogRegularModels.Dominates y' (z.map jU) →
  IsPrincipalAt (Desingularization.LogRegularModels.pullback AU.space (pullAlong iU A₀.space J)) z → IsPrincipalAt (Desingularization.LogRegularModels.pullback B.space (pullAlong (jc.comp ic) A₀.space J)) y'

def _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.ExistsGoodModelOnProductCube.IntegralClosureMonomialOfHomogeneousIdeal : Prop := ∀ (A₀ Ac AU B : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k) (ι υ : Type) [Fintype ι] [Fintype υ] (ic : A₀.K →ₐ[k] Ac.K) (μ : ι → Ac.K)
  (iU : A₀.K →ₐ[k] AU.K) (u : υ → AU.K) (N : υ → ℕ) (jc : Ac.K →ₐ[k] B.K) (jU : AU.K →ₐ[k] B.K)
  (Ξ₁ : Desingularization.LogRegularModels.IdealSheaf k Ac.K) (S : Finset (ι → ℕ)) (J : (ι → ℕ) → Desingularization.LogRegularModels.IdealSheaf k A₀.K) (n : ℕ) (z : Subalgebra k AU.K),
  _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.IsCube A₀ Ac ic μ (fun _ => 1) → _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.CubeSquare A₀ Ac AU B ic μ iU u N jc jU → Ac.IsStable Ξ₁ → (∀ d, A₀.IsStable (J d)) →
  (∀ R ∈ Ac.space, Desingularization.LogRegularModels.integralClosureIdeal R (_root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.homogeneousIdeal A₀ Ac ic μ S J R) = Desingularization.LogRegularModels.integralClosureIdeal R (mulIdeal Ξ₁ (principalIdeal ((∏ b, μ b) ^ n)) R)) →
  IsLocalSubalgebra z → (∃ R ∈ AU.space, Desingularization.LogRegularModels.Dominates z R) → (∀ d ∈ S, IsPrincipalAt (Desingularization.LogRegularModels.pullback AU.space (pullAlong iU A₀.space (J d))) z) →
  ∃ P : Desingularization.LogRegularModels.IdealSheaf k B.K, B.IsStable P ∧
    (∀ y', IsLocalSubalgebra y' → (∃ R' ∈ B.space, Desingularization.LogRegularModels.Dominates y' R') → Desingularization.LogRegularModels.pullback B.space P y' = Desingularization.LogRegularModels.spanIn y' {jc ((∏ b, μ b) ^ n)}) ∧
    ∀ y', IsPoint y' → (∃ R' ∈ B.space, Desingularization.LogRegularModels.Dominates y' R') → Desingularization.LogRegularModels.Dominates y' (z.map jU) →
      ∃ T ⊆ Desingularization.LogRegularModels.monomials B.uniformizerIdeal y', Desingularization.LogRegularModels.integralClosureIdeal y' (Desingularization.LogRegularModels.pullback B.space (mulIdeal (pullAlong jc Ac.space Ξ₁) P) y') = Desingularization.LogRegularModels.integralClosureIdeal y' T

def _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.ExistsGoodModelOnProductCube.ExistsCoordinateBallAtCubeCenter : Prop := ∀ (Ac B : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k) (υ : Type) [Fintype υ] (jc : Ac.K →ₐ[k] B.K) (v : υ → B.K) (N : υ → ℕ),
  _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.IsCube Ac B jc v N → ∀ (Ξ₁ : Desingularization.LogRegularModels.IdealSheaf k Ac.K) (ζ' η₀ : Ac.Point) (ζ : B.Point) (C : LogCoordinateSystem η₀) (y : Subalgebra k B.K), Ac.IsStable Ξ₁ →
  ζ' ∈ Ac.F.tube Ac.space → ζ ∈ B.F.tube B.space → IsRestriction jc ζ ζ' → IsCenterOnNormalizedBlowup Ac.F Ξ₁ ζ' C.R →
  Desingularization.LogRegularModels.radical C.R (Ac.uniformizerIdeal C.R) = Desingularization.LogRegularModels.radical C.R {∏ i, C.x i} → IsCenterOnNormalizedBlowup B.F (pullAlong jc Ac.space Ξ₁) ζ y →
  Desingularization.LogRegularModels.IsLogRegular B.uniformizerIdeal y ∧ ∃ q : SeriesAlgHom k B.K (C.CoordinateIndex ⊕ υ),
    IsCoordinateBall k q (Sum.elim (fun l => jc (C.coord l)) v) (Sum.elim C.isMonomialIndex fun _ => true) ∧ PreservesCoeffs q y ∧
    (∀ m ∈ Desingularization.LogRegularModels.monomials B.uniformizerIdeal y, MapsToUnitMultiple y q m) ∧
    ∀ i, if Sum.elim C.isMonomialIndex (fun _ => true) i then
      ∃ m ∈ Desingularization.LogRegularModels.monomials B.uniformizerIdeal y, ∃ m' ∈ Desingularization.LogRegularModels.monomials B.uniformizerIdeal y, Sum.elim (fun l => jc (C.coord l)) v i = m / m'
    else Sum.elim (fun l => jc (C.coord l)) v i ∈ y

def _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.ExistsGoodModelOnProductCube.TorusPreservesCoeffsStableModel : Prop := ∀ (A B : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k) (i : A.K →ₐ[k] B.K) (ι : Type) [Fintype ι] [DecidableEq ι] (v : ι → B.K) (N : ι → ℕ),
  _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.IsCube A B i v N → ∀ (W : Desingularization.LogRegularModels.IdealSheaf k B.K) (x : Subalgebra k B.K) (a : ι) (θ : SeriesAlgHom k B.K Unit), B.IsStable W → x ∈ Desingularization.LogRegularModels.normalizedBlowup B.space W →
  (∀ f, θ (i f) = C (i f)) → (∀ b, θ (v b) = if b = a then C (v b) * (1 + X ()) else C (v b)) →
  PreservesCoeffs θ x ∧ ∀ m ∈ Desingularization.LogRegularModels.monomials B.uniformizerIdeal x, MapsToUnitMultiple x θ m

def _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.ExistsGoodModelOnProductCube.PreservesCoeffsLogBlowupOfCube : Prop := ∀ (A B : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k) (i : A.K →ₐ[k] B.K) (ι : Type) [Fintype ι] (v : ι → B.K) (N : ι → ℕ),
  _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.IsCube A B i v N → ∀ (I : Desingularization.LogRegularModels.IdealSheaf k A.K) (W : Desingularization.LogRegularModels.IdealSheaf k B.K) (w : A.Point) (ζ : B.Point) (z : Subalgebra k A.K)
  (y₀ x : Subalgebra k B.K) (σ : Type) [Finite σ] (τ : SeriesAlgHom k B.K σ), A.IsStable I → B.IsStable W → w ∈ A.F.tube A.space →
  ζ ∈ B.F.tube B.space → IsRestriction i ζ w → IsCenterOnNormalizedBlowup A.F I w z → IsCenterOnNormalizedBlowup B.F (pullAlong i A.space I) ζ y₀ → IsCenterOnNormalizedBlowup B.F W ζ x → IsLogBlowupPoint B.uniformizerIdeal y₀ x →
  IsDeformation τ → PreservesCoeffs τ (z.map i) → (∀ m ∈ Desingularization.LogRegularModels.monomials A.uniformizerIdeal z, MapsToUnitMultiple (z.map i) τ (i m)) → (∀ b, MapsToUnitMultiple (z.map i) τ (v b)) →
  PreservesCoeffs τ x ∧ ∀ m ∈ Desingularization.LogRegularModels.monomials B.uniformizerIdeal x, MapsToUnitMultiple x τ m

def _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.ExistsGoodModelOnProductCube.VarsOfComplementInCube : Prop := ∀ (A₀ Ac AU : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k) (ι υ : Type) [Fintype ι] [Fintype υ] (ic : A₀.K →ₐ[k] Ac.K) (μ : ι → Ac.K)
  (iU : A₀.K →ₐ[k] AU.K) (u : υ → AU.K) (N : υ → ℕ) (cp : ι ↪ υ) (κ : Ac.K →ₐ[k] AU.K),
  _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.IsCube A₀ Ac ic μ (fun _ => 1) → _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.IsCube A₀ AU iU u N → (∀ f, κ (ic f) = iU f) → (∀ b, κ (μ b) = u (cp b)) →
  IsPureTranscendentalExtension κ (fun a : {a // a ∉ Set.range cp} => u a)

def _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.ExistsGoodModelOnProductCube.LogBlowupPullbackCube : Prop := ∀ (A B : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k) (i : A.K →ₐ[k] B.K) (ι : Type) [Fintype ι] (v : ι → B.K) (N : ι → ℕ),
  _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.IsCube A B i v N → ∀ (s s' : Desingularization.LogRegularModels.IdealSheaf k A.K) (w : A.Point) (ζ : B.Point) (R S : Subalgebra k A.K) (R' S' : Subalgebra k B.K),
  A.IsStable s → A.IsStable s' → w ∈ A.F.tube A.space → ζ ∈ B.F.tube B.space → IsRestriction i ζ w → IsCenterOnNormalizedBlowup A.F s w R → IsCenterOnNormalizedBlowup A.F s' w S →
  Desingularization.LogRegularModels.IsLogRegular A.uniformizerIdeal R → IsLogBlowupPoint A.uniformizerIdeal R S → IsCenterOnNormalizedBlowup B.F (pullAlong i A.space s) ζ R' → IsCenterOnNormalizedBlowup B.F (pullAlong i A.space s') ζ S' → IsLogBlowupPoint B.uniformizerIdeal R' S'

end Desingularization.SemistableReduction.CubeTranslations.ExistsGoodModelOnProductCube
