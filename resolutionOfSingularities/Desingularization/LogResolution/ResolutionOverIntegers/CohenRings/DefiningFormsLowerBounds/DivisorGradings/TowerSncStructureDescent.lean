import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.GaussExtension
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.GaussExtensionInvariantCover
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.ToricClosingProperties
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.UntiltSeminorms.ToricExtensionFoundations
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.RatioLevelSetCharts
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricResolution
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.IdealSheafAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.BlowupModelAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.CoherentIdealSpan
import Desingularization.LogResolution.ResolutionOverIntegers.Complements.LogCoordinateCharts.TorusQuotientDescent
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.PointLiftDescent end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.PointLiftDescent
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.AdmissibleIdealProducts end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.AdmissibleIdealProducts

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.DescentLevels end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.DescentLevels

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.DescentLevels
open Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.PointLiftDescent
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.AdmissibleIdealProducts 
universe u

section
variable {Λ : Type u} [CommRing Λ] {p e m : ℕ} {t : Fin m → Λ} {S : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.EmbeddedPointData.{u} Λ p e t} (XT : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.BlowupTorsorTower S)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.DescentLevels.point_mem_space_of_mem_lifts : ∀ (i : ℕ) {w₀ : LocalSeminorm Λ S.K} {w : LocalSeminorm Λ (XT.KT i)}, w ∈ XT.lifts i w₀ → w.R ∈ (XT.FX i).X
  | 0, _, _, h => h.1
  | _ + 1, _, _, h => h.1

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.DescentLevels.one_mem_boundaryIdeal_of_mem_lifts {w₀ : LocalSeminorm Λ S.K} (hR₀ : w₀.R ∈ S.F.X) (h1₀ : (1 : S.K) ∈ S.F.π w₀.R) :
    ∀ (i : ℕ) {w : LocalSeminorm Λ (XT.KT i)}, w ∈ XT.lifts i w₀ → (1 : XT.KT i) ∈ (XT.FX i).π w.R
  | 0, w, ⟨hR, hReq, _⟩ => by
    rw [XT.π0 _ hR]
    refine ⟨1, ?_, map_one _⟩
    have hc : w.R.comap XT.base.toAlgHom = w₀.R := by
      rw [hReq]; ext x
      simp only [Subalgebra.mem_comap, Subalgebra.mem_map]
      constructor
      · rintro ⟨y, hy, hyx⟩
        rwa [XT.base.injective hyx] at hy
      · intro hx; exact ⟨x, hx, rfl⟩
    rw [hc]
    exact Submodule.subset_span ⟨w₀.R, hR₀, ⟨le_rfl, subset_rfl⟩, h1₀⟩
  | i + 1, w, ⟨hR, w', hw', hres, _⟩ => by
    rw [(XT.isRadiusTorsorFrame i).2.2.2.1 _ hR]
    have ih := one_mem_boundaryIdeal_of_mem_lifts hR₀ h1₀ i hw'
    refine Submodule.subset_span ⟨1, ⟨w'.R, point_mem_space_of_mem_lifts XT i hw', ?_, ?_⟩, map_one _⟩
    · rw [← hres.1]; exact ⟨le_rfl, subset_rfl⟩
    · exact Submodule.subset_span ⟨w'.R, point_mem_space_of_mem_lifts XT i hw', ⟨le_rfl, subset_rfl⟩, ih⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.DescentLevels.level_residueChar : ∀ i, (XT.FX i).p = p
  | 0 => XT.p0.trans S.pe
  | i + 1 => (XT.isRadiusTorsorFrame i).2.2.2.2.1.trans (level_residueChar i)

def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.DescentLevels.levelFrame (i : ℕ) : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.InvertibleBoundaryVariety Λ (XT.KT i) i p t where
  toEquivariantBoundaryVariety := XT.FX i
  pe := level_residueChar XT i
  algebraMap_mem_boundaryIdeal := XT.boundaryContainsParameters i
  pinv R hR := by
    obtain ⟨⟨g, -, hg⟩, -⟩ := (XT.hyp i).2.2.2.2.2 R hR
    exact ⟨g, hg⟩

end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.DescentLevels

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction
open Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.AdmissibleIdealProducts  Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.PointLiftDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.DescentLevels
universe u

variable (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p]
  (red : Λ →+* κ) {e m : ℕ} (s : Fin e → Λ) (t : Fin m → Λ) (φ : Λ →+* Λ)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.towerSncStructureDescends_of (hFN : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FiniteNormalization Λ) (hTR : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.ToricResolutionOfPrincipalBoundary Λ t) (hD2 : TorusQuotientNormalizedBlowupIsLogRegular Λ p κ red s t φ)
    (hTorsorIdealAdmissible : TorsorIdealIsAdmissible Λ p κ red s t φ) (hExt : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.GaussExtensionCover.ExistsGaussExtensionInvariantCover Λ p κ red s t φ) :
    TowerSncStructureDescends Λ p κ red s t φ := by
  intro hFrobeniusLiftBase S XT C i hC ⟨σ, hσ⟩
  have hB : ChartAxioms Λ := BlowupFoundationsOfFrobeniusLift.chartAxioms_of_frobeniusLiftBase Λ hFrobeniusLiftBase
  have hv : VarietyProperties Λ := BlowupFoundationsOfFrobeniusLift.varietyProperties Λ hFrobeniusLiftBase
  have hid : IdealSheafProperties Λ := BlowupFoundationsOfFrobeniusLift.idealSheafProperties Λ hFrobeniusLiftBase
  have hp : ValuativePointProperties Λ := BlowupFoundationsOfFrobeniusLift.valuativePointProperties Λ hFrobeniusLiftBase
  have hm : ModelProperties Λ := BlowupFoundationsOfFrobeniusLift.modelProperties Λ hFrobeniusLiftBase hFN
  have hN : NormalizedBlowupProperties Λ := BlowupFoundationsOfFrobeniusLift.normalizedBlowupProperties Λ hFrobeniusLiftBase hFN
  have hN2 : NormalizedBlowupCalculus Λ := BlowupFoundationsOfFrobeniusLift.normalizedBlowupCalculus Λ hFrobeniusLiftBase hFN
  have hXv : IsNormalVariety (XT.FX i).X := (XT.FX i).var
  have hXX : IsOpenSubspace (XT.FX i).X (XT.FX i).X := ⟨subset_rfl, fun _ hR => hv.pt hXv hR⟩
  have hXne : (XT.FX i).X.Nonempty := ⟨⊤, hv.top hXv⟩
  have hself : (XT.FX i).IsBlowupModel (XT.FX i).X := (hm.self (XT.FX i)).1
  have hr : 0 < S.radiusExponent := by unfold Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.EmbeddedPointData.radiusExponent; omega
  obtain ⟨-, hgQ, hQinv, W', hW', hQW'⟩ := hD2 hFrobeniusLiftBase (XT.KT i) (XT.KT (i + 1)) i (levelFrame XT i) (XT.FX i).X (XT.FX i).X
    (XT.FX i).π unitIdeal S.radiusExponent (XT.T i) (XT.FX (i + 1)) σ.W σ.V hself hXX hXne (XT.FX i).inv hr (XT.hyp i) (XT.isRadiusTorsorFrame i)
    σ.model σ.op σ.ne σ.inv σ.snc
  have hIS := hTorsorIdealAdmissible hFrobeniusLiftBase (XT.KT i) (XT.KT (i + 1)) i (XT.FX i) (XT.FX i).X (XT.FX i).X
    (XT.FX i).π unitIdeal S.radiusExponent (XT.T i) (XT.FX (i + 1)) σ.W σ.V hself hXX hXne (XT.FX i).inv hr (XT.hyp i) (XT.isRadiusTorsorFrame i)
    σ.model σ.op σ.ne σ.inv σ.snc
  obtain ⟨-, -, hUne, -, hUcen⟩ := isBlowupModel_normalizedBlowup_extendByClosure hB hv hp hm hN hN2 σ.model σ.op σ.ne σ.inv hIS
  set Q : PointSpace Λ (XT.KT i) := Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.torusQuotient (K := XT.KT i) (normalizedBlowup σ.V (weightIdealProduct (XT.FX (i + 1)).G S.radiusExponent)) with hQdef
  have hQne : Q.Nonempty := by
    obtain ⟨R, hR⟩ := hUne
    exact ⟨_, R, hR, rfl⟩
  obtain ⟨hW'v, -, -, ⟨hπW, -, -⟩, -, -⟩ := hm.var hW'
  have hW'W' : IsOpenSubspace W' W' := ⟨subset_rfl, fun _ hR => hv.pt hW'v hR⟩
  have hπmono : ∀ R ∈ Q, IsMonomialIdealAt (pullback (XT.FX i).X (XT.FX i).π) (pullback (XT.FX i).X (XT.FX i).π) R := by
    intro R hR
    exact isMonomialIdealAt_self_of_isPrincipalAt (hid.at_pt hW'W' hπW (hQW'.1 hR)).1 (hgQ R hR).2
  obtain ⟨m, hmi, hmmono, hsncP, -, hminv⟩ :=
    hTR (XT.KT i) i (XT.FX i) (XT.boundaryContainsParameters i) W' Q hW' hQW' (fun R hR => hgQ R hR)
  have hQm : (XT.FX i).IsAdmissibleIdeal Q m := ⟨hmi, hminv hQinv, isCosupportedIn_of_isMonomialIdealAt hid (isOpenSubspace_self hQW') hmi hmmono⟩
  obtain ⟨hW'', hop, hne, hinv, hcen⟩ := isBlowupModel_normalizedBlowup_extendByClosure hB hv hp hm hN hN2 hW' hQW' hQne hQinv hQm
  refine ⟨⟨_, _, hW'', hop, hne, hinv, hsncP⟩, ?_⟩
  intro w₀ hw₀ w hw
  have hw₀L := hC.1 hw₀
  obtain ⟨⟨hR₀, h1₀, -⟩, hnorm⟩ := hw₀L
  have hwR := point_mem_space_of_mem_lifts XT i hw
  have h1 := one_mem_boundaryIdeal_of_mem_lifts XT hR₀ h1₀ i hw
  obtain ⟨wp, hRp, hres, hT⟩ := hExt hFrobeniusLiftBase (XT.KT i) (XT.KT (i + 1)) i (XT.FX i) (XT.FX i).X (XT.FX i).π unitIdeal S.radiusExponent
    (XT.T i) (XT.FX (i + 1)) hr (XT.FX i).inv (XT.hyp i) (XT.isRadiusTorsorFrame i) w hwR h1 (idealNorm S.F.X S.F.π w₀)
    (by rw [hnorm]; exact Real.exp_pos _)
  have hwp : wp ∈ XT.lifts (i + 1) w₀ := ⟨hRp, w, hw, hres, hT⟩
  obtain ⟨R₁, hR₁, hc₁⟩ := hUcen wp (hσ w₀ hw₀ hwp)
  have hc₂ := isCentredAt_comapBase hres hc₁
  obtain ⟨R₂, hR₂, hc⟩ := hcen w ⟨hwR, h1, _, ⟨R₁, hR₁, rfl⟩, hc₂⟩
  exact ⟨hwR, h1, R₂, hR₂, hc⟩

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction
