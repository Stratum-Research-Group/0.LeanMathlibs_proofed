import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.CellDecompositions
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries

namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.CubeSquareResolves
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies Desingularization.SemistableReduction.TerminalPresentations.CubeTowers
universe u
variable {k : Type u} [Field k] (vk : Valuation k NNReal) [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k]

def GaussPointsOfCubeSquare : Prop := ∀ (A₀ Ac AU B : LocalizedFrame vk) (ι υ : Type) [Fintype ι] [Fintype υ] (ic : A₀.K →ₐ[k] Ac.K) (μ : ι → Ac.K)
  (iU : A₀.K →ₐ[k] AU.K) (u : υ → AU.K) (N : υ → ℕ) (jc : Ac.K →ₐ[k] B.K) (jU : AU.K →ₐ[k] B.K) (c : υ → ℝ)
  (r : ι → ℝ) (η : A₀.Point) (η' : AU.Point) (ζ : B.Point), IsCube A₀ Ac ic μ (fun _ => 1) → CubeSquare A₀ Ac AU B ic μ iU u N jc jU →
  η ∈ A₀.F.normalizedTube → (∀ a, Real.exp (-(N a : ℝ)) < c a ∧ c a < 1) → (∀ b, Real.exp (-1) < r b ∧ r b < 1) →
  IsGaussExtension iU u c η η' → IsGaussExtension (jc.comp ic) (Sum.elim (fun b => jc (μ b)) fun a => jU (u a)) (Sum.elim r c) η ζ →
  η' ∈ AU.F.tube AU.variety ∧ ζ ∈ B.F.tube B.variety ∧ IsGaussExtension jU (fun b => jc (μ b)) r η' ζ ∧
  ∃ ζ' : Ac.Point, ζ' ∈ Ac.F.tube Ac.variety ∧ IsGaussExtension ic μ r η ζ' ∧ IsGaussExtension jc (fun a => jU (u a)) c ζ' ζ

def MonomialsMapUnderCube : Prop := ∀ (A B : LocalizedFrame vk) (i : A.K →ₐ[k] B.K) (ι : Type) [Fintype ι] (v : ι → B.K) (N : ι → ℕ),
  IsCube A B i v N → ∀ y' : Subalgebra vk.integer B.K, IsLocalSubalgebra y' → (∃ R' ∈ B.variety, Dominates y' R') →
  (∀ a, v a ∈ monomials B.boundaryIdeal y') ∧ ∀ y : Subalgebra vk.integer A.K, IsLocalSubalgebra y → (∃ R ∈ A.variety, Dominates y R) → Dominates y' (y.map (i.restrictScalars vk.integer)) →
    (∀ m ∈ monomials A.boundaryIdeal y, i m ∈ monomials B.boundaryIdeal y') ∧ ∀ p, A.boundaryIdeal y = span y {p} → B.boundaryIdeal y' = span y' {i p}

def IntegralClosureMul : Prop := ∀ {K : Type u} [Field K] [Algebra k K] (R : Subalgebra vk.integer K) (I J T U : Set K), IsPoint R →
  Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.integralClosureIdeal R I = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.integralClosureIdeal R T → Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.integralClosureIdeal R J = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.integralClosureIdeal R U →
  Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.integralClosureIdeal R {f | ∃ a ∈ span R I, ∃ b ∈ span R J, f = a * b} = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.integralClosureIdeal R {f | ∃ a ∈ T, ∃ b ∈ U, f = a * b}

def IsPrincipalAtPullbackCube : Prop := ∀ (A₀ Ac AU B : LocalizedFrame vk) (ι υ : Type) [Fintype ι] [Fintype υ] (ic : A₀.K →ₐ[k] Ac.K) (μ : ι → Ac.K)
  (iU : A₀.K →ₐ[k] AU.K) (u : υ → AU.K) (N : υ → ℕ) (jc : Ac.K →ₐ[k] B.K) (jU : AU.K →ₐ[k] B.K),
  CubeSquare A₀ Ac AU B ic μ iU u N jc jU → ∀ J : IdealSheaf vk A₀.K, A₀.IsStableIdeal J → ∀ (z : Subalgebra vk.integer AU.K) (y' : Subalgebra vk.integer B.K),
  IsLocalSubalgebra z → (∃ R ∈ AU.variety, Dominates z R) → IsPoint y' → (∃ R' ∈ B.variety, Dominates y' R') → Dominates y' (z.map jU) →
  IsPrincipalAt (pullback AU.variety (pullbackIdeal iU A₀.variety J)) z → IsPrincipalAt (pullback B.variety (pullbackIdeal (jc.comp ic) A₀.variety J)) y'

def ExistsMonomialIntegralClosureOfProduct : Prop := ∀ (A₀ Ac AU B : LocalizedFrame vk) (ι υ : Type) [Fintype ι] [Fintype υ] (ic : A₀.K →ₐ[k] Ac.K) (μ : ι → Ac.K)
  (iU : A₀.K →ₐ[k] AU.K) (u : υ → AU.K) (N : υ → ℕ) (jc : Ac.K →ₐ[k] B.K) (jU : AU.K →ₐ[k] B.K)
  (Ξ₁ : IdealSheaf vk Ac.K) (S : Finset (ι → ℕ)) (J : (ι → ℕ) → IdealSheaf vk A₀.K) (n : ℕ) (z : Subalgebra vk.integer AU.K),
  IsCube A₀ Ac ic μ (fun _ => 1) → CubeSquare A₀ Ac AU B ic μ iU u N jc jU → Ac.IsStableIdeal Ξ₁ → (∀ d, A₀.IsStableIdeal (J d)) →
  (∀ R ∈ Ac.variety, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.integralClosureIdeal R (monomialIdealSum A₀ Ac ic μ S J R) = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.integralClosureIdeal R (idealMul Ξ₁ (principalIdeal ((∏ b, μ b) ^ n)) R)) →
  IsLocalSubalgebra z → (∃ R ∈ AU.variety, Dominates z R) → (∀ d ∈ S, IsPrincipalAt (pullback AU.variety (pullbackIdeal iU A₀.variety (J d))) z) →
  ∃ P : IdealSheaf vk B.K, B.IsStableIdeal P ∧
    (∀ y', IsLocalSubalgebra y' → (∃ R' ∈ B.variety, Dominates y' R') → pullback B.variety P y' = span y' {jc ((∏ b, μ b) ^ n)}) ∧
    ∀ y', IsPoint y' → (∃ R' ∈ B.variety, Dominates y' R') → Dominates y' (z.map jU) →
      ∃ T ⊆ monomials B.boundaryIdeal y', Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.integralClosureIdeal y' (pullback B.variety (idealMul (pullbackIdeal jc Ac.variety Ξ₁) P) y') = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.integralClosureIdeal y' T

def ExistsBallAtPullbackCenter : Prop := ∀ (Ac B : LocalizedFrame vk) (υ : Type) [Fintype υ] (jc : Ac.K →ₐ[k] B.K) (v : υ → B.K) (N : υ → ℕ),
  IsCube Ac B jc v N → ∀ (Ξ₁ : IdealSheaf vk Ac.K) (ζ' η₀ : Ac.Point) (ζ : B.Point) (C : FramedSemistableRing η₀) (y : Subalgebra vk.integer B.K), Ac.IsStableIdeal Ξ₁ →
  ζ' ∈ Ac.F.tube Ac.variety → ζ ∈ B.F.tube B.variety → IsRestriction jc ζ ζ' → IsCenterOnModel Ac.F Ξ₁ ζ' C.R →
  (C.s = 0 ∧ radical C.R (Ac.boundaryIdeal C.R) = radical C.R {algebraMap k Ac.K C.ϖ * ∏ j, C.x' j}) → IsCenterOnModel B.F (pullbackIdeal jc Ac.variety Ξ₁) ζ y →
  HasLogCoordinates B.boundaryIdeal y ∧ ∃ q : PowerSeriesHom vk B.K (C.CoordIndex ⊕ υ),
    IsTranslationBall vk q (Sum.elim (fun l => jc (C.coord l)) v) (Sum.elim C.isMultiplicative fun _ => true) ∧ MapsCoeffsInto q y ∧
    (∀ m ∈ monomials B.boundaryIdeal y, ScalesByUnit y q m) ∧
    ∀ i, if Sum.elim C.isMultiplicative (fun _ => true) i then
      ∃ m ∈ monomials B.boundaryIdeal y, ∃ m' ∈ monomials B.boundaryIdeal y, Sum.elim (fun l => jc (C.coord l)) v i = m / m'
    else Sum.elim (fun l => jc (C.coord l)) v i ∈ y

def TorusMapsCoeffsIntoNormalizedBlowup : Prop := ∀ (A B : LocalizedFrame vk) (i : A.K →ₐ[k] B.K) (ι : Type) [Fintype ι] [DecidableEq ι] (v : ι → B.K) (N : ι → ℕ),
  IsCube A B i v N → ∀ (W : IdealSheaf vk B.K) (x : Subalgebra vk.integer B.K) (a : ι) (θ : PowerSeriesHom vk B.K Unit), B.IsStableIdeal W → x ∈ normalizedBlowup B.variety W →
  (∀ f, θ (i f) = C (i f)) → (∀ b, θ (v b) = if b = a then C (v b) * (1 + X ()) else C (v b)) →
  MapsCoeffsInto θ x ∧ ∀ m ∈ monomials B.boundaryIdeal x, ScalesByUnit x θ m

def DeformationPreservesLogBlowupOfCube : Prop := ∀ (A B : LocalizedFrame vk) (i : A.K →ₐ[k] B.K) (ι : Type) [Fintype ι] (v : ι → B.K) (N : ι → ℕ),
  IsCube A B i v N → ∀ (I : IdealSheaf vk A.K) (W : IdealSheaf vk B.K) (w : A.Point) (ζ : B.Point) (z : Subalgebra vk.integer A.K)
  (y₀ x : Subalgebra vk.integer B.K) (σ : Type) [Finite σ] (τ : PowerSeriesHom vk B.K σ), A.IsStableIdeal I → B.IsStableIdeal W → w ∈ A.F.tube A.variety →
  ζ ∈ B.F.tube B.variety → IsRestriction i ζ w → IsCenterOnModel A.F I w z → IsCenterOnModel B.F (pullbackIdeal i A.variety I) ζ y₀ → IsCenterOnModel B.F W ζ x → IsPointOfLogBlowup B.boundaryIdeal y₀ x →
  IsDeformationMap τ → MapsFieldOfDefinitionToPowerSeries vk ⇑τ → MapsCoeffsInto τ (z.map (i.restrictScalars vk.integer)) → (∀ m ∈ monomials A.boundaryIdeal z, ScalesByUnit (z.map (i.restrictScalars vk.integer)) τ (i m)) → (∀ b, ScalesByUnit (z.map (i.restrictScalars vk.integer)) τ (v b)) →
  MapsCoeffsInto τ x ∧ ∀ m ∈ monomials B.boundaryIdeal x, ScalesByUnit x τ m

def RemainingVariablesFree : Prop := ∀ (A₀ Ac AU : LocalizedFrame vk) (ι υ : Type) [Fintype ι] [Fintype υ] (ic : A₀.K →ₐ[k] Ac.K) (μ : ι → Ac.K)
  (iU : A₀.K →ₐ[k] AU.K) (u : υ → AU.K) (N : υ → ℕ) (cp : ι ↪ υ) (κ : Ac.K →ₐ[k] AU.K),
  IsCube A₀ Ac ic μ (fun _ => 1) → IsCube A₀ AU iU u N → (∀ f, κ (ic f) = iU f) → (∀ b, κ (μ b) = u (cp b)) →
  IsPurelyTranscendentalBy κ (fun a : {a // a ∉ Set.range cp} => u a)

def LogBlowupPullbackCube : Prop := ∀ (A B : LocalizedFrame vk) (i : A.K →ₐ[k] B.K) (ι : Type) [Fintype ι] (v : ι → B.K) (N : ι → ℕ),
  IsCube A B i v N → ∀ (s s' : IdealSheaf vk A.K) (w : A.Point) (ζ : B.Point) (R S : Subalgebra vk.integer A.K) (R' S' : Subalgebra vk.integer B.K),
  A.IsStableIdeal s → A.IsStableIdeal s' → w ∈ A.F.tube A.variety → ζ ∈ B.F.tube B.variety → IsRestriction i ζ w → IsCenterOnModel A.F s w R → IsCenterOnModel A.F s' w S →
  HasLogCoordinates A.boundaryIdeal R → IsPointOfLogBlowup A.boundaryIdeal R S → IsCenterOnModel B.F (pullbackIdeal i A.variety s) ζ R' → IsCenterOnModel B.F (pullbackIdeal i A.variety s') ζ S' → IsPointOfLogBlowup B.boundaryIdeal R' S'

end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.CubeSquareResolves
