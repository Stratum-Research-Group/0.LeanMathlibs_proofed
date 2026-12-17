import Desingularization.LogResolution.ResolutionOverIntegers.Complements.LogCoordinateCharts.MapLocalSeminorm
import Desingularization.LogResolution.ResolutionOverIntegers.Complements.LogCoordinateCharts.RingEquivLogCoordinates
import Desingularization.LogResolution.ResolutionOverIntegers.Complements.LogCoordinateCharts.IdealSheafTransport
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BoundaryVarietyDefiningForms
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.SubalgebraTransport end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.SubalgebraTransport
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.IdealPushforward end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.IdealPushforward

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction
open Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.SubalgebraTransport Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.IdealPushforward
universe u

namespace IdealPushforward
open Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.SubalgebraTransport
variable {Λ : Type u} [CommRing Λ] {p e m : ℕ} {t : Fin m → Λ}

variable {S : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.EmbeddedPointData Λ p e t} (XT : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.BlowupTorsorTower S)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.IdealPushforward.mem_normalizedBlowup_iff_mapSubalgebra_mem (R : Subalgebra Λ S.K) : R ∈ normalizedBlowup S.F.X S.F.π ↔ mapSubalgebra XT.base R ∈ (XT.FX 0).X := by
  rw [XT.pts0, comap_mapSubalgebra]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.IdealPushforward.boundaryIdeal_mapSubalgebra_eq_image_pullback (R : Subalgebra Λ S.K) (hR : R ∈ normalizedBlowup S.F.X S.F.π) :
    (XT.FX 0).π (mapSubalgebra XT.base R) = (XT.base : S.K → XT.KT 0) '' pullback S.F.X S.F.π R := by
  rw [XT.π0 _ ((mem_normalizedBlowup_iff_mapSubalgebra_mem XT R).1 hR), comap_mapSubalgebra]

def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.IdealPushforward.idealToBase (J : IdealSheaf Λ (XT.KT 0)) : IdealSheaf Λ S.K := fun R => (XT.base.symm : XT.KT 0 → S.K) '' J (mapSubalgebra XT.base R)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.IdealPushforward.mapIdealSheaf_symm_eq_idealToBase (J : IdealSheaf Λ (XT.KT 0)) : mapIdealSheaf XT.base.symm J = idealToBase XT J := by
  funext R; unfold mapIdealSheaf idealToBase; rw [AlgEquiv.symm_symm]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.IdealPushforward.mapPointSpace_level_zero_eq_normalizedBlowup : mapPointSpace XT.base.symm (XT.FX 0).X = normalizedBlowup S.F.X S.F.π := by
  ext R; unfold mapPointSpace; rw [AlgEquiv.symm_symm]
  exact (mem_normalizedBlowup_iff_mapSubalgebra_mem XT R).symm

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.IdealPushforward.isAdmissibleIdeal_idealToBase (hB : ChartAxioms Λ) (hI : IdealSheafProperties Λ) {J : IdealSheaf Λ (XT.KT 0)} (hJ : (XT.FX 0).IsAdmissibleIdeal (XT.FX 0).X J) :
    S.F.IsAdmissibleIdeal (normalizedBlowup S.F.X S.F.π) (idealToBase XT J) := by
  have hidl : IsCoherentIdeal (normalizedBlowup S.F.X S.F.π) (idealToBase XT J) := by
    intro A hA hAsub
    have hA' : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart (mapSubalgebra XT.base A) := isNormalAffineChart_mapSubalgebra XT.base hB hA
    have hsub' : spec (mapSubalgebra XT.base A) ⊆ (XT.FX 0).X := by
      intro R' hR'
      rw [mem_spec_mapSubalgebra_iff XT.base hB] at hR'
      have := (mem_normalizedBlowup_iff_mapSubalgebra_mem XT _).1 (hAsub hR')
      rwa [mapSubalgebra_mapSubalgebra_symm] at this
    obtain ⟨T, hTf, hTA, ⟨f, hfT, hf0⟩, hT⟩ := hJ.1 _ hA' hsub'
    refine ⟨(XT.base.symm : XT.KT 0 → S.K) '' T, hTf.image _, ?_, ⟨_, ⟨f, hfT, rfl⟩, (map_ne_zero _).2 hf0⟩, ?_⟩
    · rintro _ ⟨t, ht, rfl⟩
      exact (mem_mapSubalgebra_iff XT.base).1 (hTA ht)
    · intro R hR
      show (XT.base.symm : XT.KT 0 → S.K) '' J (mapSubalgebra XT.base R) = _
      rw [hT _ ((mapSubalgebra_mem_spec_mapSubalgebra_iff XT.base hB).2 hR), ← spanIn_mapSubalgebra_image, mapSubalgebra_symm_mapSubalgebra]
  refine ⟨hidl, idealSheaf_inv_of_grading_zero _ hidl, ?_⟩
  intro R hR
  have hR1 := (mem_normalizedBlowup_iff_mapSubalgebra_mem XT R).1 hR
  have hc := hJ.2.2 _ hR1
  rw [hI.pull_self (XT.FX 0).var (XT.FX 0).idl hR1, boundaryIdeal_mapSubalgebra_eq_image_pullback XT R hR] at hc
  have := Set.image_mono (f := (XT.base.symm : XT.KT 0 → S.K)) hc
  rw [image_symm_image, ← radicalIn_mapSubalgebra_image, mapSubalgebra_symm_mapSubalgebra] at this
  exact this

end IdealPushforward

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.existsSncStructureNearOfBlowupTube_of_chartAxioms (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p]
  (red : Λ →+* κ) {e m : ℕ} (s : Fin e → Λ) (t : Fin m → Λ) (φ : Λ →+* Λ) (hB : ChartAxioms Λ) (hI : IdealSheafProperties Λ) (hM : ModelProperties Λ) : ExistsSncStructureNearOfBlowupTube Λ p κ red s t φ := by
  intro _ S XT C hC hD
  obtain ⟨σ, hσ⟩ := hD
  obtain ⟨J, hJ, hW⟩ := σ.model
  have hq := IdealPushforward.isAdmissibleIdeal_idealToBase XT hB hI hJ
  have hmod : S.F.IsBlowupModel (normalizedBlowup (normalizedBlowup S.F.X S.F.π) (IdealPushforward.idealToBase XT J)) := hM.isModel_blowup (SubalgebraTransport.isBlowupModel_normalizedBlowup hM S.F) hq
  have hnv := hM.var (SubalgebraTransport.isBlowupModel_normalizedBlowup hM S.F)
  let V' : PointSpace Λ S.K := {R | mapSubalgebra XT.base R ∈ σ.V}
  have hchart : ∀ R ∈ V', ∃ A, Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart A ∧ R ∈ spec A ∧ spec A ⊆ V' := by
    intro R hR
    obtain ⟨A', hA', hRA', hA'V⟩ := σ.op.2 _ hR
    refine ⟨mapSubalgebra XT.base.symm A', isNormalAffineChart_mapSubalgebra XT.base.symm hB hA', ?_, ?_⟩
    · rw [← mapSubalgebra_symm_mapSubalgebra XT.base R, mapSubalgebra_mem_spec_mapSubalgebra_iff XT.base.symm hB]; exact hRA'
    · intro R'' hR''
      rw [mem_spec_mapSubalgebra_iff XT.base.symm hB, AlgEquiv.symm_symm] at hR''
      exact hA'V hR''
  have hsub : V' ⊆ normalizedBlowup (normalizedBlowup S.F.X S.F.π) (IdealPushforward.idealToBase XT J) := by
    intro R hR
    have h1 := σ.op.1 hR
    rw [hW] at h1
    have := mapSubalgebra_mem_normalizedBlowup XT.base.symm hB h1
    rwa [mapSubalgebra_symm_mapSubalgebra, IdealPushforward.mapPointSpace_level_zero_eq_normalizedBlowup, IdealPushforward.mapIdealSheaf_symm_eq_idealToBase] at this
  have hsnc : ∀ R ∈ V', IsStrictNormalCrossingsPrincipal (pullback S.F.X S.F.π) R := by
    intro R hR
    have hs := σ.snc _ hR
    have h1 := σ.op.1 hR
    rw [hW] at h1
    obtain ⟨R0, hR0, -, -, -, -, -, -, hd⟩ := h1
    have hloc : IsLocalSubalgebra (mapSubalgebra XT.base R) := by
      obtain ⟨A', -, hRA', -⟩ := σ.op.2 _ hR
      exact (hB.spec_iff.1 hRA').1
    have hp1 : pullback (XT.FX 0).X (XT.FX 0).π (mapSubalgebra XT.base R) = spanIn (mapSubalgebra XT.base R) ((XT.FX 0).π R0) :=
      hI.pull_at (XT.FX 0).var hR0 hloc hd
    have hR0b : mapSubalgebra XT.base.symm R0 ∈ normalizedBlowup S.F.X S.F.π := by rw [IdealPushforward.mem_normalizedBlowup_iff_mapSubalgebra_mem, mapSubalgebra_mapSubalgebra_symm]; exact hR0
    have hπ := IdealPushforward.boundaryIdeal_mapSubalgebra_eq_image_pullback XT _ hR0b
    rw [mapSubalgebra_mapSubalgebra_symm] at hπ
    rw [hπ] at hp1
    have hlocR : IsLocalSubalgebra R := (isLocalSubalgebra_mapSubalgebra_iff XT.base).1 hloc
    have hdR : Dominates R (mapSubalgebra XT.base.symm R0) := by
      have := (dominates_mapSubalgebra_iff XT.base.symm).2 hd; rwa [mapSubalgebra_symm_mapSubalgebra] at this
    have hpp := hI.pull_pull (J := S.F.π) S.F.var hnv.1 hnv.2.2.1.1 hlocR ⟨_, hR0b, hdR⟩
    have hpa := hI.pull_at (J := pullback S.F.X S.F.π) hnv.1 hR0b hlocR hdR
    have he : pullback S.F.X S.F.π (mapSubalgebra XT.base.symm (mapSubalgebra XT.base R)) = (XT.base.symm : XT.KT 0 → S.K) '' pullback (XT.FX 0).X (XT.FX 0).π (mapSubalgebra XT.base R) := by
      rw [hp1, ← spanIn_mapSubalgebra_image, mapSubalgebra_symm_mapSubalgebra, image_symm_image, ← hpp, hpa]
    have := isStrictNormalCrossingsPrincipal_mapSubalgebra XT.base.symm he hs
    rwa [mapSubalgebra_symm_mapSubalgebra] at this
  obtain ⟨R1, hR1⟩ := σ.ne
  let σ' : SncModelStructure S.F :=
    { W := normalizedBlowup (normalizedBlowup S.F.X S.F.π) (IdealPushforward.idealToBase XT J)
      V := V'
      model := hmod
      op := ⟨hsub, hchart⟩
      ne := ⟨mapSubalgebra XT.base.symm R1, by show mapSubalgebra XT.base (mapSubalgebra XT.base.symm R1) ∈ σ.V; rw [mapSubalgebra_mapSubalgebra_symm]; exact hR1⟩
      inv := fun R hR => by
        obtain ⟨A, hA, hRA, hAV⟩ := hchart R hR
        exact ⟨A, hA, inv_of_grading_zero _ A, hRA, hAV⟩
      snc := hsnc }
  obtain ⟨-, -, U, hU, hwU, hUC⟩ := hC
  refine ⟨σ', ?_⟩
  refine ⟨Set.singleton_subset_iff.2 S.hw, U, hU, Set.singleton_subset_iff.2 hwU, ?_⟩
  rintro w₀ ⟨hw₀U, hw₀L⟩
  have hw₀C := hUC ⟨hw₀U, hw₀L⟩
  obtain ⟨hX, h1, -⟩ := hw₀L.1
  have hn : w₀.R ∈ normalizedBlowup S.F.X S.F.π := ((hnv.2.2.2.2.2 w₀.R).2 ⟨hX, h1⟩).1
  have hL : mapLocalSeminorm XT.base w₀ ∈ XT.lifts 0 w₀ := by
    show (mapLocalSeminorm XT.base w₀).R ∈ (XT.FX 0).X ∧ (mapLocalSeminorm XT.base w₀).R = w₀.R.map XT.base.toAlgHom ∧
      ∀ f, (mapLocalSeminorm XT.base w₀).v (XT.base f) = w₀.v f
    exact ⟨(IdealPushforward.mem_normalizedBlowup_iff_mapSubalgebra_mem XT _).1 hn, rfl, mapLocalSeminorm_apply XT.base w₀⟩
  obtain ⟨-, -, R, hR, hc⟩ := hσ w₀ hw₀C hL
  refine ⟨hX, h1, mapSubalgebra XT.base.symm R, ?_, ?_⟩
  · show mapSubalgebra XT.base (mapSubalgebra XT.base.symm R) ∈ σ.V
    rw [mapSubalgebra_mapSubalgebra_symm]; exact hR
  · rw [← mapLocalSeminorm_isCentredAt_iff XT.base, mapSubalgebra_mapSubalgebra_symm]; exact hc

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction
