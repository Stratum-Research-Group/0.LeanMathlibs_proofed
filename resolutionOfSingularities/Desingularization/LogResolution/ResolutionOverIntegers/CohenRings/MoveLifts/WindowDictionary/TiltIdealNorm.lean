import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.ProductPullbackNormTransfer
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.BoundaryTube
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.ChartCorrespondenceTheorems
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.NormDescentLocallyProduct
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.SupOverOneUnits
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.UntiltSeminorms.ToricExtensionFoundations
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.UntiltSeminorms.BlowupFoundations
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas NNReal
open Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc (IsZariskiLocallyProduct HasGenericFibers HomogeneousClosureOfNormBounds boundaryTube IsSurjectiveOnLocalRings)

universe u

namespace ExistsDescentOfBallConstTiltIdeal

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

section
variable {V : PerfectCompleteValuation p O} {Λ kb : Type u} [CommRing Λ] [IsLocalRing Λ] [Field kb] [CharP kb p] [Desingularization.LogResolution.FFiniteCharPos kb] {m : ℕ} {t : Fin m → Λ}
  {K Kb : Type u} [Field K] [Algebra Λ K] [Field Kb] [Algebra kb Kb]

noncomputable def tiltIdealNorm (W : PointSpace kb Kb) (J : IdealSheaf kb Kb) (τ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TiltPoint V kb Kb) : ℝ :=
  sSup {t | ∃ R ∈ W, (R ≤ τ.R ∧ ∀ f ∈ R, τ.seminorm f ≤ 1 ∧ (τ.seminorm f < 1 ↔ ¬ IsUnitIn R f)) ∧ ∃ f ∈ J R, t = τ.seminorm f}

theorem idealNorm_eq_tiltIdealNorm_of_liesOver {τ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TiltPoint V kb Kb} {w : LocalSeminorm kb Kb} (h : τ.LiesOver w) (W : PointSpace kb Kb) (J : IdealSheaf kb Kb) :
    idealNorm W J w = tiltIdealNorm W J τ := by
  unfold idealNorm tiltIdealNorm LocalSeminorm.IsCentredAt
  rw [h.1]
  simp only [h.2]

theorem tiltIdealNorm_le_one {W : PointSpace kb Kb} {J : IdealSheaf kb Kb} (hJ : ∀ R ∈ W, J R ⊆ R) (τ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TiltPoint V kb Kb) :
    tiltIdealNorm W J τ ≤ 1 := by
  apply Real.sSup_le _ zero_le_one
  rintro t ⟨R, hR, hc, f, hf, rfl⟩
  exact (hc.2 f (hJ R hR hf)).1

end

section
variable {V : PerfectCompleteValuation p O} {Λ kb : Type u} [CommRing Λ] [IsLocalRing Λ] [Field kb] [CharP kb p] [Desingularization.LogResolution.FFiniteCharPos kb] {m : ℕ} {t : Fin m → Λ}
  {K Kb : Type u} [Field K] [Algebra Λ K] [FaithfulSMul Λ K] [Field Kb] [Algebra kb Kb] [FaithfulSMul kb Kb]
  {jj : ℕ} (T : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TiltPairWithChartBasis V Λ K kb Kb t jj)

theorem exists_mem_charts_isChartLift_of_corresponds {P : UntiltPoint V Λ K t} {τ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TiltPoint V kb Kb} (h : T.Corresponds P τ) : ∃ D ∈ T.ch, ∃ j, D.IsChartLift V P j := by
  obtain ⟨D, hD, j, τ', hj, -, -⟩ := h
  exact ⟨D, hD, j, hj⟩

theorem exists_liesOver_of_corresponds {P : UntiltPoint V Λ K t} {τ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TiltPoint V kb Kb} (h : T.Corresponds P τ) : ∃ w : LocalSeminorm kb Kb, τ.LiesOver w := by
  obtain ⟨D, -, j, τ', -, hτ, -⟩ := h
  exact NormFunctionTransfer.exists_liesOver_of_seminorm_le_one V τ (NormFunctionTransfer.seminorm_algebraMap_le_one_of_isChartForm V D τ τ' hτ)

theorem exists_piNorm_ball_self_of_isChartLift {P : UntiltPoint V Λ K t} {D : DoubleChart p Λ K kb Kb} (hD : D ∈ T.ch) {j : D.S →+* WittVector p O}
    (h : D.IsChartLift V P j) : ∃ r, T.IsUniformizerNorm P r ∧ T.InClosedBall P P r :=
  ⟨_, ⟨D, hD, j, h, rfl⟩, ⟨D, hD, j, j, h, h, NormFunctionTransfer.isNear_self V D.C j, by
    rw [NormFunctionTransfer.chartDistance_self]; simp⟩⟩

theorem exists_corresponds_of_isChartLift (hAC : MonicPolynomialsHaveRoots V) {D : DoubleChart p Λ K kb Kb} (hD : D ∈ T.ch)
    {P : UntiltPoint V Λ K t} {j : D.S →+* WittVector p O} (h : D.IsChartLift V P j) : ∃ τ, T.Corresponds P τ := by
  obtain ⟨τP, τ, hτ, hc⟩ := NormFunctionTransfer.exists_isChartForm_corresponds_of_isChartLift V hAC (fun n S _ => TiltCorrespondence.everyPointCorrespondsToTilt V n S)
    (existsTiltPointOfChartPoint V Λ K kb Kb) D P j h
  exact ⟨τP, D, hD, j, τ, h, hτ, hc⟩

theorem exists_corresponds_of_mem_boundaryTube {red₀ : Λ →+* kb} {e : ℕ} {s : Fin e → Λ} {φ : Λ →+* Λ} (hW : FrobeniusLiftBase Λ p kb red₀ s t φ)
    (hAC : MonicPolynomialsHaveRoots V) {P : UntiltPoint V Λ K t} {w : LocalSeminorm Λ K} (hP : P.LiesOver w) (hw : w ∈ Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.boundaryTube T.F T.F.X) :
    ∃ τ, T.Corresponds P τ := by
  obtain ⟨hwX, hπ, R, ⟨hR, hb⟩, hc⟩ := hw
  obtain ⟨D, hD, hRD⟩ := T.cov R hR hb
  obtain ⟨j, hj⟩ := NormFunctionTransfer.exists_isChartLift_of_mem_boundaryTube V T hW hAC (existsChartLiftOfUntiltPoint_of_frobeniusLiftBase V Λ K kb Kb hW) (FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.chartAxioms_of_frobeniusLiftBase Λ hW)
    (FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.varietyProperties Λ hW) (FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.idealSheafProperties Λ hW) hD ⟨hwX, hπ, R, ⟨hRD, hb⟩, hc⟩ hP
  exact exists_corresponds_of_isChartLift T hAC hD hj

end

end ExistsDescentOfBallConstTiltIdeal

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer
