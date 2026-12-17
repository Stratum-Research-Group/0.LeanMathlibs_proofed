import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.CutOutByMinors.ChartBallPreparation
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.GaussPointLocalStructure
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies Desingularization.SemistableReduction.TerminalPresentations.CubeTowers Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions
universe u
section
variable {k K K' : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] [Field K'] [Algebra k K']
structure GaussExtensionPushData (η : SeminormPoint vk K) (P : List (LocalPresentation vk K)) (Am : Subalgebra vk.integer K) (C : FramedSemistableRing η) (h H : K) (i : K →ₐ[k] K') (u : K')
    (m : ℝ) (η₁ : SeminormPoint vk K) (η' η₁' : SeminormPoint vk K') (R' : Subalgebra vk.integer K') (ψ : LocalPresentation vk K') : Prop where
  vars : IsPurelyTranscendentalBy i ![u]
  m_pos : 0 < m
  m_lt : m < 1
  xval : ∀ l, η₁'.v (i (C.x l)) = η.v (C.x l)
  gext : IsGaussExtension i ![u] ![m] η η'
  gext₁ : IsGaussExtension i ![u] ![m] η₁ η₁'
  top : η₁.R = ⊤ ∧ η'.R = ⊤ ∧ η₁'.R = ⊤
  fixes : ∀ p ∈ P, IsInvariantUnderUnitPolydisc η₁ p.τ
  H_pow : ∃ N : ℕ, H = h ^ N
  pt : IsPoint R'
  cen : η'.HasCenter R'
  cen₁ : η₁'.HasCenter R'
  loc : R' ∈ spec (Algebra.adjoin vk.integer (i '' (Am : Set K) ∪ {u / i H}))
  dom : Dominates R' (C.R.map (i.restrictScalars vk.integer))
  u_mem : u / i H ∈ nonunitsIn R'
  fam : IsFamilyAt η₁' R' (Algebra.adjoin vk.integer (i '' (Am : Set K) ∪ {u / i H})) ψ
  scales : ScalesByUnit R' ψ.τ (i h * (u / i H))
  gauss : ∀ R'' : Subalgebra vk.integer K', η'.HasCenter R'' → MapsCoeffsInto ψ.τ R'' →
    ∀ f ∈ R'', η₁'.v f = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.gaussNorm η' (ψ.τ f)
  ball : IsInvariantUnderEtaleBall η₁'
  ground₁ : ∀ c : k, η₁'.v (algebraMap k K' c) = vk c
end
variable {k : Type u} [Field k] (vk : Valuation k NNReal) [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk]

def ExistsPreparedChart (n : ℕ) : Prop := ∀ {K : Type u} [Field K] [Algebra k K] {j : ℕ} (K₀ : IntermediateField k K) (χ : Fin j → K)
  (η : SeminormPoint vk K) (A R₀ : Subalgebra vk.integer K) (P : List (LocalPresentation vk K)), TorusInvariantSetup K₀ χ η A R₀ P → Algebra.trdeg k K₀ ≤ n →
  ∀ Ψ : Finset K, 0 ∉ Ψ → ∃ (A' R₀' Am : Subalgebra vk.integer K) (C : FramedSemistableRing η) (N : ℕ) (x : Fin N → K) (B : PowerSeriesHom vk K (Fin N)) (h : K),
    ChartBallPreparation K₀ χ η A P Ψ A' R₀' Am C x B h ∧ ∀ ψ ∈ Ψ, C.IsAdaptedMonomial ψ

def ExistsGaussExtensionLift : Prop := ∀ {K : Type u} [Field K] [Algebra k K] {j : ℕ} (K₀ : IntermediateField k K) (χ : Fin j → K)
  (η : SeminormPoint vk K) (A : Subalgebra vk.integer K) (P : List (LocalPresentation vk K)) (Ψ : Finset K) (A' R₀' Am : Subalgebra vk.integer K) (C : FramedSemistableRing η) (N : ℕ)
  (x : Fin N → K) (B : PowerSeriesHom vk K (Fin N)) (h : K), ChartBallPreparation K₀ χ η A P Ψ A' R₀' Am C x B h → ∀ t : ℝ, 0 < t → t < 1 →
  ∃ (N' : ℕ) (H : K) (η₁ : SeminormPoint vk K), 0 < N' ∧
    ∀ (K' : Type u) [Field K'] [Algebra k K'] (i : K →ₐ[k] K') (u : K'), IsPurelyTranscendentalBy i ![u] →
      ∃ (η' η₁' : SeminormPoint vk K') (R' : Subalgebra vk.integer K') (ψ : LocalPresentation vk K'), GaussExtensionPushData η P Am C h H i u (t ^ N') η₁ η' η₁' R' ψ
variable [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k]

def ExistsGoodModelOfInvariantChart : Prop := ∀ (A : LocalizedFrame vk) (s : IdealSheaf vk A.K) (η : A.Point) (R : Subalgebra vk.integer A.K) (l : List (LocalPresentation vk A.K)) (p : A.K)
  (C : FramedSemistableRing η), A.IsStableIdeal s → η.R = ⊤ → IsCenterOnModel A.F s η R → A.c.IsPresentationWordAt R l → A.boundaryIdeal R = span R {p} → C.HasMonomialDenominators R → C.IsMonomial p →
  p ∈ span C.R {g | ∃ c : k, vk c < 1 ∧ g = algebraMap k A.K c} → C.s = 0 → (∀ q ∈ l, C.PreservesCoordinates q.τ) →
  ∃ I, A.IsStableIdeal I ∧ ∃ ξ, IsCenterOnModel A.F I η ξ ∧ HasLogCoordinates A.boundaryIdeal ξ ∧ Dominates ξ R
end Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups
