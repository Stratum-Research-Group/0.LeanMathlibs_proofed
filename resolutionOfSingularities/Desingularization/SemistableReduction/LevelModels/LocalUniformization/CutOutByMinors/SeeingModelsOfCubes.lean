import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.CutOutByMinors.GaussExtensionPushData
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies Desingularization.SemistableReduction.TerminalPresentations.CubeTowers Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions
open Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies (VariableIndex variableBound)
universe u
section
variable {k K K' : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] [Field K'] [Algebra k K']
def IsPreservedByExtensionsAndTori (P : List (LocalPresentation vk K)) (i : K →ₐ[k] K') {s : ℕ} (v : Fin s → K') {η' : SeminormPoint vk K'} (C' : FramedSemistableRing η') : Prop :=
  (∀ q ∈ P, ∀ τ' : PowerSeriesHom vk K' (Fin q.N), IsExtensionFixing i v q.τ τ' → C'.PreservesCoordinates τ') ∧
  ∀ b (τ' : PowerSeriesHom vk K' Unit), IsVariableTorus i v b τ' → C'.PreservesCoordinates τ'
end
variable {k : Type u} [Field k] (vk : Valuation k NNReal) [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk]
def ExistsChartOnPushedGaussExtension (n : ℕ) : Prop := ∀ {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K'] {j : ℕ}
  (K₀ : IntermediateField k K) (χ : Fin j → K) (η : SeminormPoint vk K) (A : Subalgebra vk.integer K) (P : List (LocalPresentation vk K)) (Ψ : Finset K)
  (A' R₀' Am : Subalgebra vk.integer K) (C : FramedSemistableRing η) (N : ℕ) (x : Fin N → K) (B : PowerSeriesHom vk K (Fin N)) (h H : K) (i : K →ₐ[k] K') (u : K')
  (m : ℝ) (η₁ : SeminormPoint vk K) (η' η₁' : SeminormPoint vk K') (R' : Subalgebra vk.integer K') (ψ : LocalPresentation vk K'),
  ChartBallPreparation K₀ χ η A P Ψ A' R₀' Am C x B h → GaussExtensionPushData η P Am C h H i u m η₁ η' η₁' R' ψ → Algebra.trdeg k K₀ ≤ n →
  ∃ (s : ℕ) (c : Fin s → ℝ), (∀ b, 0 < c b ∧ c b < 1) ∧
    ∀ (K'' : Type u) [Field K''] [Algebra k K''] (i' : K' →ₐ[k] K'') (v : Fin s → K'') (η₁'' : SeminormPoint vk K''),
      IsPurelyTranscendentalBy i' v → IsGaussExtension i' v c η₁' η₁'' → ∀ Φ : Finset K'',
      (∀ g ∈ Φ, ∃ f, C.IsMonomial f ∧ ∃ (a : ℤ) (e : Fin s → ℤ), g = i' (i f) * i' u ^ a * ∏ b, v b ^ e b) →
      ∃ C₁ : FramedSemistableRing η₁'', C₁.HasMonomialDenominators (Algebra.adjoin vk.integer (i' '' (R' : Set K') ∪ Set.range v)) ∧ (∀ g ∈ Φ, C₁.IsAdaptedMonomial g) ∧
        (∀ τ : PowerSeriesHom vk K'' (Fin ψ.N), IsExtensionFixing i' v ψ.τ τ → C₁.PreservesCoordinates τ) ∧ IsPreservedByExtensionsAndTori P (i'.comp i) (Fin.cons (i' u) v) C₁ ∧ C₁.s = 0
def ExistsDescendedRegularChart : Prop := ∀ {K : Type u} [Field K] [Algebra k K] (η η₁ : SeminormPoint vk K) (R : Subalgebra vk.integer K) (ψ : LocalPresentation vk K) (C₁ : FramedSemistableRing η₁)
  (p : K), η.R = ⊤ → η₁.R = ⊤ → IsPoint R → η.HasCenter R → p ∈ R → p ≠ 0 → MapsCoeffsInto ψ.τ R → ScalesByUnit R ψ.τ p →
  (∀ f ∈ R, η₁.v f = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.gaussNorm η (ψ.τ f)) → C₁.HasMonomialDenominators R → C₁.IsMonomial p →
  p ∈ span C₁.R {g | ∃ c : k, vk c < 1 ∧ g = algebraMap k K c} → C₁.s = 0 → C₁.PreservesCoordinates ψ.τ →
  ∃ C' : FramedSemistableRing η, C'.HasMonomialDenominators R ∧ (∀ f ∈ C₁.R, ∀ n : ℕ, p ^ n * f ∈ C'.R → f ∈ C'.R) ∧
    (∀ f ∈ C'.R, f ∈ monomials (principalIdeal p) C'.R ↔ C'.IsMonomial f) ∧
    (∀ {σ : Type} (τ : PowerSeriesHom vk K σ), IsDeformationMap τ → C₁.PreservesCoordinates τ → (∀ f ∈ R, HasCoeffsIn (away C'.R p : Set K) (τ f)) → C'.PreservesCoordinates τ) ∧ C'.s = 0
def ExistsStableChartOnGaussExtension (n : ℕ) : Prop := ∀ {K : Type u} [Field K] [Algebra k K] {j : ℕ} (K₀ : IntermediateField k K) (χ : Fin j → K)
  (η : SeminormPoint vk K) (A R₀ : Subalgebra vk.integer K) (P : List (LocalPresentation vk K)), TorusInvariantSetup K₀ χ η A R₀ P → Algebra.trdeg k K₀ ≤ n →
  ∀ p : K, p ≠ 0 → η.v p < 1 → ∃ (s N : ℕ) (c : Fin s → ℝ), 0 < N ∧ (∀ a, η.v p ^ N < c a ∧ c a < 1) ∧
    ∀ (K' : Type u) [Field K'] [Algebra k K'] (i : K →ₐ[k] K') (v : Fin s → K') (η' : SeminormPoint vk K'), IsPurelyTranscendentalBy i v → IsGaussExtension i v c η η' →
      ∃ C' : FramedSemistableRing η', C'.HasMonomialDenominators (Algebra.adjoin vk.integer (i '' (A : Set K) ∪ Set.range v)) ∧ (∀ a, i p ^ N / v a ∈ C'.R) ∧
        C'.IsMonomial (i p) ∧ i p ∈ span C'.R {g | ∃ c : k, vk c < 1 ∧ g = algebraMap k K' c} ∧ IsPreservedByExtensionsAndTori P i v C' ∧ C'.s = 0
def TorusOfCubeIsProduct : Prop := (∀ {K : Type u} [Field K] [Algebra k K] {j : ℕ} (G : TorusGrading vk K j) (tor : LocalPresentation vk K) (S R : Subalgebra vk.integer K),
    Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsTorusPresentation G tor → G.IsHomogeneousSubalgebra S → S ≤ R → IsLocalSubalgebra R → IsInHenselization R S tor.τ) ∧
  ∀ (A B : LocalizedFrame vk) (i : A.K →ₐ[k] B.K) (ι : Type) [Fintype ι] (v : ι → B.K) (N : ι → ℕ) (s : ℕ) (e : Fin s ≃ ι)
    (η' : B.Point) (C' : FramedSemistableRing η'), IsCube A B i v N → IsPreservedByExtensionsAndTori [A.c.tor] i (fun a => v (e a)) C' → C'.PreservesCoordinates B.c.tor.τ
variable [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k]
section
variable {vk}
def CubeHasSeeingStableModel (A : LocalizedFrame vk) (w : A.Point) (J : IdealSheaf vk A.K) : Prop :=
  ∃ (s N : ℕ) (c : Fin s → ℝ), 0 < N ∧ (∀ a, Real.exp (-(N : ℝ)) < c a ∧ c a < 1) ∧
    ∀ (B : LocalizedFrame vk) (i : A.K →ₐ[k] B.K) (ι : Type) [Fintype ι] (v : ι → B.K) (e : Fin s ≃ ι), IsCube A B i v (fun _ => N) →
      ∃ W, B.IsStableIdeal W ∧ ∀ z ∈ B.F.normalizedTube, ∀ w' ∈ A.levelSet w, IsRestriction i z w' → (∀ a, z.v (v (e a)) = c a) →
        B.BoundsIdealAt W (pullbackIdeal i A.variety J) z
end
def LogCoordinatesOrCube (n : ℕ) : Prop := ∀ A : LocalizedFrame vk, A.degreeZeroTrdeg ≤ n → ∀ w ∈ A.F.normalizedTube, ∀ η, A.c.IsGaussPoint w η → η.R = ⊤ → ∀ J, A.IsStableIdeal J →
  (∃ I, A.IsStableIdeal I ∧ ∃ ξ ∈ normalizedBlowup A.variety I, η.HasCenter ξ ∧ HasLogCoordinates A.boundaryIdeal ξ ∧ IsPrincipalAt (pullback A.variety J) ξ) ∨ CubeHasSeeingStableModel A w J
def ExistsSeeingModelOfCube : Prop := ∀ (A : LocalizedFrame vk) (m : ℕ), A.CodimLE m → A.ExtendsEquivalenceOnSmallerFrames m 0 → ∀ w ∈ A.F.normalizedTube, ∀ J, A.IsStableIdeal J → CubeHasSeeingStableModel A w J →
  ∃ I, A.IsStableIdeal I ∧ ∀ w' ∈ A.levelSet w, HasNormalizedTubeNeighborhood A.F (A.BoundsIdealAt I J) w'
def ExistsSeeingModelOfLogCoordinates : Prop := ∀ (A : LocalizedFrame vk), ∀ w ∈ A.F.normalizedTube, ∀ η ∈ A.levelSet w, ∀ J, A.IsStableIdeal J →
  (∃ I, A.IsStableIdeal I ∧ ∃ ξ ∈ normalizedBlowup A.variety I, η.HasCenter ξ ∧ HasLogCoordinates A.boundaryIdeal ξ ∧ IsPrincipalAt (pullback A.variety J) ξ) →
  ∃ I, A.IsStableIdeal I ∧ ∀ w' ∈ A.levelSet w, HasNormalizedTubeNeighborhood A.F (A.BoundsIdealAt I J) w'
end Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups
