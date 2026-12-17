import Desingularization.SemistableReduction.PolydiscInvariance.MonomialLocalization
import Desingularization.SemistableReduction.PolydiscInvariance.FixingExtensions
import Desingularization.SemistableReduction.PolydiscInvariance.ChartDescentDefs
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.CubeTranslations.DirectionConclusionOfNotInvariantBall
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.Cubes Desingularization.SemistableReduction.CubeTranslations
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem isCoordinateBall_unique (hDeformationExtension : DeformationExtensionProperties k) {σ : Type} [Fintype σ] {x : σ → K} {ε : σ → Bool} {q q' : SeriesAlgHom k K σ}
    (h : IsCoordinateBall k q x ε) (h' : IsCoordinateBall k q' x ε) : q = q' := by
  refine hDeformationExtension.uniq x q q' h.2.1 (fun f => ?_) (fun i => ?_)
  · rw [h.1 f, h'.1 f]
  · rw [h.2.2.2.1 i, h'.2.2.2.1 i]

theorem isCoordinateTranslation_unique (hDeformationExtension : DeformationExtensionProperties k) {η : Desingularization.LogRegularModels.SeminormPoint k K} (Cr : LogCoordinateSystem η) {l : Cr.CoordinateIndex} {α α' : SeriesAlgHom k K Unit}
    (hs : IsSeparablyGenerated k Cr.coord) (h : Cr.IsCoordinateTranslation l α) (h' : Cr.IsCoordinateTranslation l α') : α = α' := by
  refine hDeformationExtension.uniq Cr.coord α α' hs (fun f => ?_) (fun i => ?_)
  · rw [h.1 f, h'.1 f]
  · rw [h.2 i, h'.2 i]

theorem isSeparablyGenerated_coord (hR : RegularChartLogCoordCorrespondence k) {η : Desingularization.LogRegularModels.SeminormPoint k K} (Cr : LogCoordinateSystem η) : IsSeparablyGenerated k Cr.coord := by
  obtain ⟨⟨q, hq, -⟩, -⟩ := hR.ball Cr
  exact hq.2.1

theorem preservesChart_of_isCoordinateBall (hR : RegularChartLogCoordCorrespondence k) (hDeformationExtension : DeformationExtensionProperties k) {η : Desingularization.LogRegularModels.SeminormPoint k K} (Cr : LogCoordinateSystem η) {q : SeriesAlgHom k K Cr.CoordinateIndex}
    (h : IsCoordinateBall k q Cr.coord Cr.isMonomialIndex) : Cr.PreservesChart q := by
  obtain ⟨⟨q', hq', hk⟩, -⟩ := hR.ball Cr
  rw [isCoordinateBall_unique hDeformationExtension h hq']
  exact hk

theorem preservesChart_of_isCoordinateTranslation (hR : RegularChartLogCoordCorrespondence k) (hDeformationExtension : DeformationExtensionProperties k) {η : Desingularization.LogRegularModels.SeminormPoint k K} (Cr : LogCoordinateSystem η) {l : Cr.CoordinateIndex} {α : SeriesAlgHom k K Unit}
    (h : Cr.IsCoordinateTranslation l α) : Cr.PreservesChart α := by
  obtain ⟨-, hax, -⟩ := hR.ball Cr
  obtain ⟨α', h', hk⟩ := hax l
  rw [isCoordinateTranslation_unique hDeformationExtension Cr (isSeparablyGenerated_coord hR Cr) h h']
  exact hk

theorem exists_preservesCoeffs_rescaleSeries_pow (hD : PreservesCoeffsAfterScaling k) {η : Desingularization.LogRegularModels.SeminormPoint k K} (Cr : LogCoordinateSystem η) {R : Subalgebra k K} {p : K}
    (hb : LiesOverRegular Cr R p) {σ : Type} (τ : SeriesAlgHom k K σ) (hmv : IsDeformation τ) (hk : Cr.PreservesChart τ) :
    ∃ M₀ : ℕ, ∀ M ≥ M₀, PreservesCoeffs (rescaleSeries (fun _ => p ^ M) τ) (R : Set K) := by
  obtain ⟨-, hpC, -, -, T, j, N, hT, hj, hj0, hpj, hjT, hloc⟩ := hb
  exact hD τ Cr.R _ R p j N T hmv hk.1 hpC hj hj0 hpj hT hjT rfl hloc

theorem exists_forall_le {ι : Type} [Finite ι] (f : ι → ℕ) : ∃ M, ∀ i, f i ≤ M := by
  obtain ⟨M, hM⟩ := (Set.finite_range f).bddAbove
  exact ⟨M, fun i => hM ⟨i, rfl⟩⟩

end Desingularization.SemistableReduction.CubeTranslations.DirectionConclusionOfNotInvariantBall
