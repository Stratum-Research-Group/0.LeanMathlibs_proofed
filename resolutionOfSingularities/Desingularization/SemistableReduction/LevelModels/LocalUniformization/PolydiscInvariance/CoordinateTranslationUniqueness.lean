import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.MonomialDenominators
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.UniquenessOfDeformationMaps
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.ChartDescentRegularRadii
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.DirectionConclusionOfNotBallInvariant
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies Desingularization.SemistableReduction.TerminalPresentations.CubeTowers Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls
universe u
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]

theorem isTranslationBall_unique (hPowerSeriesExtensionProperties : PowerSeriesExtensionProperties vk) {σ : Type} [Fintype σ] {x : σ → K} {ε : σ → Bool} {q q' : PowerSeriesHom vk K σ}
    (h : IsTranslationBall vk q x ε) (h' : IsTranslationBall vk q' x ε) : q = q' := by
  refine hPowerSeriesExtensionProperties.uniq x q q' h.2.1 (fun f => by rw [h.1 f, h'.1 f]) (fun i => ?_)
  rw [h.2.2.2.1 i, h'.2.2.2.1 i]

theorem isCoordinateTranslation_unique (hPowerSeriesExtensionProperties : PowerSeriesExtensionProperties vk) {η : SeminormPoint vk K} (Cr : FramedSemistableRing η) {l : Cr.CoordIndex} {α α' : PowerSeriesHom vk K Unit}
    (hs : IsSeparablyGenerated vk Cr.coord) (h : Cr.IsCoordinateTranslation l α) (h' : Cr.IsCoordinateTranslation l α') : α = α' := by
  refine hPowerSeriesExtensionProperties.uniq Cr.coord α α' hs (fun f => by rw [h.1 f, h'.1 f]) (fun i => ?_)
  rw [h.2.2 i, h'.2.2 i]

theorem isSeparablyGenerated_coord (hR : SemistableChartLogCoordinates vk) {η : SeminormPoint vk K} (Cr : FramedSemistableRing η) : IsSeparablyGenerated vk Cr.coord := by
  obtain ⟨⟨q, hq, -⟩, -⟩ := hR.ball Cr
  exact hq.2.1

theorem preservesCoordinates_of_isTranslationBall (hR : SemistableChartLogCoordinates vk) (hPowerSeriesExtensionProperties : PowerSeriesExtensionProperties vk) {η : SeminormPoint vk K} (Cr : FramedSemistableRing η) {q : PowerSeriesHom vk K Cr.CoordIndex}
    (h : IsTranslationBall vk q Cr.coord Cr.isMultiplicative) : Cr.PreservesCoordinates q := by
  obtain ⟨⟨q', hq', hk⟩, -⟩ := hR.ball Cr
  rw [isTranslationBall_unique hPowerSeriesExtensionProperties h hq']
  exact hk

theorem preservesCoordinates_of_isCoordinateTranslation (hR : SemistableChartLogCoordinates vk) (hPowerSeriesExtensionProperties : PowerSeriesExtensionProperties vk) {η : SeminormPoint vk K} (Cr : FramedSemistableRing η) {l : Cr.CoordIndex} {α : PowerSeriesHom vk K Unit}
    (h : Cr.IsCoordinateTranslation l α) : Cr.PreservesCoordinates α := by
  obtain ⟨-, hax, -⟩ := hR.ball Cr
  obtain ⟨α', h', hk⟩ := hax l
  rw [isCoordinateTranslation_unique hPowerSeriesExtensionProperties Cr (isSeparablyGenerated_coord hR Cr) h h']
  exact hk

theorem exists_rescaleBy_pow_mapsCoeffsInto_of_preservesCoordinates (hD : ScaledMapsCoeffsIntoOfDenominatorDividingPow vk) {η : SeminormPoint vk K} (Cr : FramedSemistableRing η) {R : Subalgebra vk.integer K} {p : K}
    (hb : LiesOverRegularRing Cr R p) {σ : Type} (τ : PowerSeriesHom vk K σ) (hmv : IsDeformationMap τ) (hk : Cr.PreservesCoordinates τ) :
    ∃ M₀ : ℕ, ∀ M ≥ M₀, MapsCoeffsInto (rescaleBy (fun _ => p ^ M) τ) (R : Set K) := by
  obtain ⟨-, hpC, -, -, T, j, N, hT, hj, hj0, hpj, hjT, hloc⟩ := hb
  exact hD τ Cr.R _ R p j N T hmv hk.1 hpC hj hj0 hpj hT hjT rfl hloc

theorem exists_forall_le_of_finite {ι : Type} [Finite ι] (f : ι → ℕ) : ∃ M, ∀ i, f i ≤ M := by
  obtain ⟨M, hM⟩ := (Set.finite_range f).bddAbove
  exact ⟨M, fun i => hM ⟨i, rfl⟩⟩

end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.DirectionConclusionOfNotBallInvariant
