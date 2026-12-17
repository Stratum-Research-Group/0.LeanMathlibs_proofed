import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.CompatibleGenericPointMembership
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.LevelFieldTranscendenceDegree
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.BoundaryIdealAtSuccessorLevel
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.ResidueAlgEquivDescent
import Desingularization.LogResolution.ResolutionOverIntegers.Complements.LogCoordinateCharts.PullbackBoundaryTorusCoord
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.LogCoordinateTransport end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.LogCoordinateTransport
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.ResidueDescent
open Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.LogCoordinateTransport
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
universe u

variable {Λ : Type u} [CommRing Λ] {p e m : ℕ} {t : Fin m → Λ} {S : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.EmbeddedPointData Λ p e t}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.ResidueDescent.pullback_level_succ_eq_span_pow_of_isBlowupModel [IsDomain Λ] [IsLocalRing Λ] [IsNoetherianRing Λ] [CharZero Λ] [Fact p.Prime] {κW : Type u} [Field κW] [CharP κW p] {redW : Λ →+* κW} {sW : Fin e → Λ} {φW : Λ →+* Λ} (hW : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Λ p κW redW sW t φW) (hFN : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FiniteNormalization Λ) (XT : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.BlowupTorsorTower S) (k : ℕ)
    {W : PointSpace Λ (XT.KT (k + 1))} (hW : (XT.FX (k + 1)).IsBlowupModel W) {R₁ : Subalgebra Λ (XT.KT (k + 1))}
    (h : R₁ ∈ W) : pullback (XT.FX (k + 1)).X (XT.FX (k + 1)).π R₁ = spanIn R₁ {XT.T k ^ S.radiusExponent} := by
  obtain ⟨J, -, rfl⟩ := hW
  obtain ⟨R, hR, -, -, -, -, -, -, hdom⟩ := h
  unfold pullback
  apply Set.Subset.antisymm
  · apply RadiusTorsor.spanIn_subset_spanIn
    rintro f ⟨R₂, hR₂, hd, hf⟩
    rw [boundaryIdeal_level_succ_eq_span_pow hW hFN XT k R₂ hR₂] at hf
    exact RadiusTorsor.spanIn_mono hd.1 subset_rfl hf
  · apply RadiusTorsor.spanIn_subset_spanIn
    rintro _ rfl
    apply Submodule.subset_span
    exact ⟨R, hR, hdom, by rw [boundaryIdeal_level_succ_eq_span_pow hW hFN XT k R hR]; exact RadiusTorsor.mem_spanIn_self _ _⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.ResidueDescent.descends_succ [IsDomain Λ] [IsLocalRing Λ] [IsNoetherianRing Λ] [CharZero Λ] [Fact p.Prime] {κW : Type u} [Field κW] [CharP κW p] {redW : Λ →+* κW} {sW : Fin e → Λ} {φW : Λ →+* Λ} (hW : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Λ p κW redW sW t φW) (hFN : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FiniteNormalization Λ) (XT : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.BlowupTorsorTower S) {k : ℕ}
    (H : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.BundledBoundaryVariety Λ p t (k + 1)) (ym : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.EquivariantMapToProductAffineSpace S H) (xm : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.TowerGenericPoint XT H) (C : Set (LocalSeminorm Λ S.K)) (hC : S.IsNhd C)
    (hsnc : ∀ R ∈ H.F.X, IsStrictNormalCrossingsPrincipal (pullback H.F.X H.F.π) R)
    (hT : ∀ R ∈ H.F.X, ∀ i, ym.T i ∈ R ∧ H.F.π R = spanIn R {ym.T i ^ S.radiusExponent})
    (hag : ∀ x : S.e.η, ∃ hx : (x : S.KY) ∈ ym.η, ∃ hy : ym.ρ ⟨x, hx⟩ ∈ xm.η,
      xm.ρ ⟨_, hy⟩ = XT.toLevelField (k + 1) (S.e.ρ x))
    (hagT : ∀ i, ∃ h : ym.T i ∈ xm.η, xm.ρ ⟨_, h⟩ = XT.torusCoordinates (k + 1) i)
    (hlift : ∀ w₀ ∈ C, ∀ w' ∈ XT.lifts (k + 1) w₀, ∃ wH : LocalSeminorm Λ H.K, wH.R ∈ H.F.X ∧ PointOverResidue xm.η xm.ρ wH w' ∧
      ∃ R ∈ H.F.X, wH.IsCentredAt R)
    (hη : ym.η = S.e.η) : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.HasSncStructureContainingLifts XT C (k + 1) := by
  have hall := forall_mem_genericPoint_of_compatible ym xm hη hag hagT
  set e := residueAlgEquiv xm hall with hedef
  have heT : ∀ i, e (ym.T i) = XT.torusCoordinates (k + 1) i := by
    intro i
    obtain ⟨h, hv⟩ := hagT i
    rw [← hv, ← residueAlgEquiv_apply xm hall ⟨_, h⟩]
  apply descends_of_residueAlgEquiv hW ym xm C hall hsnc _ _ _ hlift
  · intro R hR W hWm hRW
    rw [(Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.idealSheafProperties Λ hW).pull_self H.F.var H.F.idl hR, (hT R hR (Fin.last k)).2, ← spanIn_mapSubalgebra_image,
      Set.image_singleton, map_pow, heT, torusCoordinates_last]
    exact pullback_level_succ_eq_span_pow_of_isBlowupModel hW hFN XT k hWm hRW
  · set t := Set.range (XT.toLevelField (k + 1)) ∪ Set.range (XT.torusCoordinates (k + 1))
    refine apply_mem_piece_of_forall_generators e H.F.G (XT.FX (k + 1)).G ((e.symm : XT.KT (k + 1) → H.K) '' t) ?_ ?_
    · rintro _ ⟨_, (⟨kk, rfl⟩ | ⟨i, rfl⟩), rfl⟩
      · obtain ⟨y, rfl⟩ := S.e.surj kk
        obtain ⟨hx, hy, hval⟩ := hag y
        refine ⟨0, ?_, ?_⟩
        · have h1 : e.symm (XT.toLevelField (k + 1) (S.e.ρ y)) = ym.ρ ⟨y, hx⟩ := by
            rw [← hval, ← residueAlgEquiv_apply xm hall ⟨_, hy⟩]; simp [e]
          rw [h1]; exact ym.deg0 _
        · rw [e.apply_symm_apply]; exact toLevelField_mem_piece_zero XT _ _
      · refine ⟨Pi.single i 1, ?_, ?_⟩
        · have h1 : e.symm (XT.torusCoordinates (k + 1) i) = ym.T i := by rw [← heT]; simp
          rw [h1]; exact ym.Thom i
        · rw [e.apply_symm_apply]; exact torusCoordinates_mem_piece_single XT _ _
    · intro z _
      have hle : Subfield.closure t ≤
          (Subfield.closure ((e.symm : XT.KT (k + 1) → H.K) '' t)).comap (e.symm : XT.KT (k + 1) →+* H.K) := by
        rw [Subfield.closure_le]
        intro x hx
        exact Subfield.subset_closure ⟨x, hx, rfl⟩
      have hz : e z ∈ Subfield.closure t := subfieldClosure_toLevelField_torusCoordinates_eq_top XT (k + 1) ▸ trivial
      have hz' := hle hz
      rw [Subfield.mem_comap] at hz'
      have : (e.symm : XT.KT (k + 1) →+* H.K) (e z) = z := e.symm_apply_apply z
      rw [this, Subfield.mem_closure_iff] at hz'
      exact hz'
  · intro w₀ hw₀ w' hw'
    obtain ⟨hR, _, _, _, hv⟩ := hw'
    have hL : idealNorm S.F.X S.F.π w₀ = Real.exp (-1) := (hC.1 hw₀).2
    have hv0 : w'.v (XT.T k) ≠ 0 := by
      intro h0
      have hr : 0 < S.radiusExponent := by unfold Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.EmbeddedPointData.radiusExponent; omega
      rw [h0, zero_pow hr.ne', hL] at hv
      exact (Real.exp_pos (-1)).ne' hv.symm
    have hmem : XT.T k ∈ w'.R := by
      by_contra hn; exact hv0 (w'.junk _ hn)
    have hu : IsUnitIn w'.R (XT.T k) := by
      by_contra hn; exact hv0 ((w'.supp _ hmem).2 hn)
    rw [boundaryIdeal_level_succ_eq_span_pow hW hFN XT k _ hR]
    exact RadiusTorsor.one_mem_spanIn_of_isUnitIn (isUnitIn_pow hu _)

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.ResidueDescent
