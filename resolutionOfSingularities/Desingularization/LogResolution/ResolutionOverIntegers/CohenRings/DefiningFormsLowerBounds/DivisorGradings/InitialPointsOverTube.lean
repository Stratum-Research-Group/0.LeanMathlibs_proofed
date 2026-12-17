import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.InitialVarietyAndBlowupFrame
import Desingularization.LogResolution.ResolutionOverIntegers.Complements.LogCoordinateCharts.AmbientQuasiProjectivity
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricExtension
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.UnitBall
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.InitialVariety
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization (IsOpenInProjectiveSpaceWith pullbackAlong projectiveChart normalizedClosure)
open Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction (NormClosureOpenInBoundaryBlowupModel NormSphereTopologyInduced)
universe u

def toClosedEmbedding {k K KY : Type u} [CommRing k] [Field K] [Algebra k K] [Field KY] [Algebra k KY] {F : EquivariantBoundaryVariety k K 0}
    {FY : EquivariantBoundaryVariety k KY 0} (e : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.ClosedSubvarietyEmbedding F FY) : Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.ClosedEmbedding F FY :=
  ⟨e.η, e.mem, e.ρ, e.surj, e.ker, e.pts, e.π_eq, e.π_pre, e.off⟩

theorem isStrictNormalCrossingsPrincipal_congr {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K] {π π' : IdealSheaf Λ K} {R : Subalgebra Λ K}
    (h : π R = π' R) : IsStrictNormalCrossingsPrincipal π R ↔ IsStrictNormalCrossingsPrincipal π' R := by
  unfold IsStrictNormalCrossingsPrincipal IsSncAt
  rw [h]

section
variable {Λ : Type u} [CommRing Λ] [IsLocalRing Λ] {p : ℕ} [Fact p.Prime] {κ : Type u} [Field κ] [CharP κ p]
  {red : Λ →+* κ} {e m : ℕ} {s : Fin e → Λ} {t : Fin m → Λ} {φ : Λ →+* Λ}

theorem chart_mem_openSubset (hB : FrobeniusLiftBase Λ p κ red s t φ) (hFN : FiniteNormalization Λ) (S : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.EmbeddedPointData.{u} Λ p e t) :
    S.e.η ∈ S.σY.V ∧ (1 : S.KY) ∈ pullback S.FY.X S.FY.π S.e.η := by
  obtain ⟨hL, UY, -, hwU, hsub⟩ := S.near
  have hwY : S.wY ∈ S.FY.tube S.σY.V := hsub ⟨hwU rfl, hL rfl⟩
  obtain ⟨hRX, h1, R, hRV, hc⟩ := hwY
  obtain ⟨hle, -, -⟩ := S.hover
  exact mem_and_one_mem_pullback_of_le hB hFN S.σY.model S.σY.op hRV S.e.mem (one_mem_boundaryIdeal_of_le hB hRX S.e.mem hle h1) (hc.1.trans hle)

noncomputable def levelZeroGenericPoint (hB : FrobeniusLiftBase Λ p κ red s t φ) (hFN : FiniteNormalization Λ) (S : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.EmbeddedPointData.{u} Λ p e t) (XT : BlowupTorsorTower S)
    (hNormClosureOpen : NormClosureOpenInBoundaryBlowupModel Λ) : TowerGenericPoint XT (initialBlowupFrame hB hFN S) where
  η := S.e.η
  mem := by
    show S.e.η ∈ (initialVariety hB hFN S).X
    rw [initialVariety_space]; exact (chart_mem_openSubset hB hFN S).1
  off := Eq.mpr (congrArg (fun s => (1 : S.KY) ∈ s) (initialBlowupFrame_boundaryIdeal_apply hB hFN S S.e.η)) (chart_mem_openSubset hB hFN S).2
  ρ := XT.base.toAlgHom.comp S.e.ρ
  surj := XT.base.surjective.comp S.e.surj
  ker := fun x => (map_eq_zero_iff XT.base XT.base.injective).trans (S.e.ker x)
  model := by
    obtain ⟨W, h1, h2⟩ := hNormClosureOpen S.K S.KY (XT.KT 0) S.F S.FY (toClosedEmbedding S.e) S.σY (XT.FX 0) XT.base XT.pts0 XT.π0
      (chart_mem_openSubset hB hFN S).1
    refine ⟨W, h1, ?_⟩
    show IsOpenSubspace (normalizedClosure (initialVariety hB hFN S).X S.e.η (XT.base.toAlgHom.comp S.e.ρ)) W
    rw [initialVariety_space]; exact h2

def initialPointsOverTube (S : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.EmbeddedPointData.{u} Λ p e t) : Set (LocalSeminorm Λ S.K) :=
  {w₀ | w₀ ∈ S.F.normSphere ∧ ∃ wY₀ ∈ S.FY.tube S.σY.V, S.e.PointLiesOver wY₀ w₀}

theorem isNhd_initialPointsOverTube (hNormSphereTopologyInduced : NormSphereTopologyInduced Λ) (S : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.EmbeddedPointData.{u} Λ p e t) : S.IsNhd (initialPointsOverTube S) := by
  obtain ⟨hL, UY, hUY, hwU, hsub⟩ := S.near
  have hwY : S.wY ∈ S.FY.tube S.σY.V := hsub ⟨hwU rfl, hL rfl⟩
  obtain ⟨U, hU, hwU', hfin⟩ := hNormSphereTopologyInduced S.K S.KY S.F S.FY (toClosedEmbedding S.e) UY hUY S.w S.hw S.wY (hL rfl) S.hover (hwU rfl)
  refine ⟨fun w h => h.1, ⟨S.hw, S.wY, hwY, S.hover⟩, U, hU, hwU', fun w₀ hw₀ => ⟨hw₀.2, ?_⟩⟩
  obtain ⟨wY₀, ⟨hU₀, hL₀⟩, hov⟩ := hfin w₀ hw₀
  exact ⟨wY₀, hsub ⟨hU₀, hL₀⟩, hov⟩

end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.InitialVariety
