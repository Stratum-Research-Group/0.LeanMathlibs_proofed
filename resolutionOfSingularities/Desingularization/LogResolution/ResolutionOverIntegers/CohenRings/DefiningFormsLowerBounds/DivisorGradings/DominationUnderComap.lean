import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.BoundaryIdealPullbackSucc
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.TowerResidueMapCoordinates
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.DivisorConstruction
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.GaussExtension
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.DefiningForms
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.BlowupModelOfRadiusTorsor
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.BoundaryIdealLevelPullback
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.SpanInMonotonicity
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.PreimageLyingUnder end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.PreimageLyingUnder
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.PreimageDomination
open Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.PreimageLyingUnder
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
universe u

variable {Λ : Type u} [CommRing Λ] {p e m : ℕ} {t : Fin m → Λ}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.PreimageDomination.isUnitIn_apply_iff_comap {L M : Type u} [Field L] [Algebra Λ L] [Field M] [Algebra Λ M] (b : L ≃ₐ[Λ] M)
    {R : Subalgebra Λ M} {y : L} : IsUnitIn R (b y) ↔ IsUnitIn (R.comap b.toAlgHom) y := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, fun h0 => h2 (by rw [h0, map_zero]), ?_⟩
    show b y⁻¹ ∈ R
    rw [map_inv₀]
    exact h3
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, fun h0 => h2 (b.injective (by rw [h0, map_zero])), ?_⟩
    have h4 : b y⁻¹ ∈ R := h3
    rwa [map_inv₀] at h4

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.PreimageDomination.dominates_comap {L M : Type u} [Field L] [Algebra Λ L] [Field M] [Algebra Λ M] (b : L ≃ₐ[Λ] M)
    {R R0 : Subalgebra Λ M} (h : Dominates R R0) : Dominates (R.comap b.toAlgHom) (R0.comap b.toAlgHom) := by
  refine ⟨fun y hy => h.1 hy, fun y ⟨hy, hn⟩ => ⟨h.1 hy, fun hu => ?_⟩⟩
  have h2 := h.2 ⟨hy, fun hu0 => hn ((isUnitIn_apply_iff_comap b).1 hu0)⟩
  exact h2.2 ((isUnitIn_apply_iff_comap b).2 hu)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.PreimageDomination.ideal_subset_self [IsDomain Λ] [IsNoetherianRing Λ] {L : Type u} [Field L] [Algebra Λ L] [FaithfulSMul Λ L] {Y : PointSpace Λ L} {J : IdealSheaf Λ L} (hY : IsNormalVariety Y)
    (hJ : IsCoherentIdeal Y J) {R : Subalgebra Λ L} (hR : R ∈ Y) : J R ⊆ R := by
  obtain ⟨A, hA, hRA, hAY⟩ := VarietyProperties.exists_chart_mem_spec_subset hY hR
  obtain ⟨S, -, hSA, -, hS⟩ := hJ A hA hAY
  rw [hS R hRA]
  have hAR := VarietyProperties.le_of_mem_spec hRA
  exact spanIn_induction (fun x => x ∈ R) R.zero_mem (fun _ _ a b => R.add_mem a b) (fun r hr _ hx => R.mul_mem hr hx)
    (fun s hs => hAR (hSA hs))

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.PreimageDomination.isUnitIn_of_isUnitIn_preimage {L M : Type u} [Field L] [Algebra Λ L] [Field M] [Algebra Λ M] {η : Subalgebra Λ L}
    (ρ : η →ₐ[Λ] M) {R : Subalgebra Λ M} {z : L} (hz : z ∈ η) (h : IsUnitIn (preimage ρ R) z) : IsUnitIn R (ρ ⟨z, hz⟩) := by
  obtain ⟨h1, hne, h2⟩ := h
  obtain ⟨hz1, h1'⟩ := (mem_preimage ρ).1 h1
  obtain ⟨hz', h2'⟩ := (mem_preimage ρ).1 h2
  rw [apply_inv ρ hz hz' hne] at h2'
  refine ⟨h1', fun h0 => ?_, h2'⟩
  have he : (⟨z, hz⟩ : η) * ⟨z⁻¹, hz'⟩ = 1 := Subtype.ext (mul_inv_cancel₀ hne)
  have hc := congrArg ρ he
  rw [map_mul, map_one, h0, zero_mul] at hc
  exact zero_ne_one hc

section
variable [IsDomain Λ] [IsLocalRing Λ] [IsNoetherianRing Λ] [CharZero Λ] {S : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.EmbeddedPointData Λ p e t} {XT : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.BlowupTorsorTower S} {H : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.BundledBoundaryVariety Λ p t 0}
  (ym : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.EquivariantMapToProductAffineSpace S H) (xm : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.TowerGenericPoint XT H)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.PreimageDomination.exists_point_dominated_by_preimage {R : Subalgebra Λ (XT.KT 0)} {RA : Subalgebra Λ H.K} (hRAX : RA ∈ H.F.X) (hRAη : RA ≤ xm.η)
    (hmap : ∀ x : xm.η, (x : H.K) ∈ RA → xm.ρ x ∈ R ∧ (IsUnitIn R (xm.ρ x) → IsUnitIn RA (x : H.K))) :
    ∃ RYA ∈ S.FY.X, RYA ≤ ym.η ∧ (∀ y : ym.η, (y : S.KY) ∈ RYA → ym.ρ y ∈ RA) ∧
      Dominates (preimage ym.ρ (preimage xm.ρ R)) RYA := by
  obtain ⟨RY, hRY, hle, hloc⟩ := ym.dom RA hRAX
  have hmem : ∀ z ∈ RY, z ∈ preimage ym.ρ (preimage xm.ρ R) := by
    intro z hz
    have h1 := (hloc ⟨z, hle hz⟩ hz).1
    exact (mem_preimage _).2 ⟨hle hz, (mem_preimage _).2 ⟨hRAη h1, (hmap ⟨_, hRAη h1⟩ h1).1⟩⟩
  refine ⟨RY, hRY, hle, fun y hy => (hloc y hy).1, hmem, fun z ⟨hz, hn⟩ => ⟨hmem z hz, fun hu => ?_⟩⟩
  have h1 := (hloc ⟨z, hle hz⟩ hz).1
  have h2 := isUnitIn_of_isUnitIn_preimage ym.ρ (hle hz) hu
  have h3 := isUnitIn_of_isUnitIn_preimage xm.ρ (hRAη h1) h2
  exact (hloc ⟨z, hle hz⟩ hz).2 hn ((hmap ⟨_, hRAη h1⟩ h1).2 h3)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.PreimageDomination.dominates_of_dominates_comap_base (hag : ∀ x : S.e.η, ∃ hx : (x : S.KY) ∈ ym.η, ∃ hy : ym.ρ ⟨x, hx⟩ ∈ xm.η,
      xm.ρ ⟨_, hy⟩ = XT.toLevelField 0 (S.e.ρ x))
    {R : Subalgebra Λ (XT.KT 0)} {RY1 : Subalgebra Λ S.KY} (hRY1 : RY1 ∈ S.FY.X) (hle : RY1 ≤ S.e.η)
    (hdom : Dominates (R.comap XT.base.toAlgHom) ((RY1.comap S.e.η.val).map S.e.ρ)) :
    Dominates (preimage ym.ρ (preimage xm.ρ R)) RY1 := by
  have hb := chartAxioms_of_isNoetherianRing Λ
  have hL := VarietyProperties.isLocalSubalgebra_of_mem hb S.FY.var hRY1
  have hmem : ∀ z (hz : z ∈ RY1), ∃ hx : z ∈ ym.η, ∃ hy : ym.ρ ⟨z, hx⟩ ∈ xm.η,
      xm.ρ ⟨_, hy⟩ = XT.base (S.e.ρ ⟨z, hle hz⟩) ∧ S.e.ρ ⟨z, hle hz⟩ ∈ (RY1.comap S.e.η.val).map S.e.ρ := by
    intro z hz
    obtain ⟨hx, hy, he⟩ := hag ⟨z, hle hz⟩
    exact ⟨hx, hy, he, ⟨⟨z, hle hz⟩, hz, rfl⟩⟩
  have hQ : ∀ z ∈ RY1, z ∈ preimage ym.ρ (preimage xm.ρ R) := by
    intro z hz
    obtain ⟨hx, hy, he, hm⟩ := hmem z hz
    refine (mem_preimage _).2 ⟨hx, (mem_preimage _).2 ⟨hy, ?_⟩⟩
    rw [he]
    exact hdom.1 hm
  refine ⟨hQ, fun z ⟨hz, hn⟩ => ⟨hQ z hz, fun hu => ?_⟩⟩
  obtain ⟨hx, hy, he, hm⟩ := hmem z hz
  have h3 := isUnitIn_of_isUnitIn_preimage xm.ρ hy (isUnitIn_of_isUnitIn_preimage ym.ρ hx hu)
  rw [he] at h3
  have h4 := (isUnitIn_apply_iff_comap XT.base).1 h3
  have h5 := not_isUnitIn_map_of_not_isUnitIn S.e.ρ S.e.ker hle hL ⟨z, hle hz⟩ hz hn
  exact (hdom.2 ⟨hm, h5⟩).2 h4

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.PreimageDomination.map_boundaryIdeal_subset_and_generates {R : Subalgebra Λ (XT.KT 0)} (hRL : IsLocalSubalgebra R) {RA : Subalgebra Λ H.K} (hRAX : RA ∈ H.F.X)
    (hRAη : RA ≤ xm.η) (hmap : ∀ x : xm.η, (x : H.K) ∈ RA → xm.ρ x ∈ R ∧ (IsUnitIn R (xm.ρ x) → IsUnitIn RA (x : H.K)))
    {m : H.K} (hπA : H.F.π RA = spanIn RA {m}) {RYA : Subalgebra Λ S.KY} (hRYA : RYA ∈ S.FY.X)
    (hleA : RYA ≤ ym.η) (hmapA : ∀ y : ym.η, (y : S.KY) ∈ RYA → ym.ρ y ∈ RA)
    (hdomA : Dominates (preimage ym.ρ (preimage xm.ρ R)) RYA) :
    (∀ x : ym.η, (x : S.KY) ∈ S.FY.π RYA → ym.ρ x ∈ spanIn RA {m}) ∧
      m ∈ spanIn RA {z | ∃ x : ym.η, (x : S.KY) ∈ S.FY.π RYA ∧ z = ym.ρ x} := by
  have hπ := ym.πeq RA hRAX
  rw [hπA] at hπ
  constructor
  · intro x hx
    rw [hπ]
    exact Submodule.subset_span ⟨x, RYA, hRYA, hleA, hx, hmapA, rfl⟩
  · have h0 : m ∈ pullbackAlong S.FY.X ym.η ym.ρ S.FY.π RA := by
      rw [← hπ]
      exact Submodule.subset_span rfl
    refine spanIn_subset_of_subset ?_ h0
    rintro z ⟨x, RY, hRY, hle, hx, hmp, rfl⟩
    apply Submodule.subset_span
    refine ⟨x, ideal_subset_of_le_of_dominates S.FY.var S.FY.idl (isLocalSubalgebra_preimage ym.ρ ym.ker (isLocalSubalgebra_preimage xm.ρ xm.ker hRL)) hRY hRYA ?_ hdomA hx, rfl⟩
    intro y hy
    have h1 := hmp ⟨y, hle hy⟩ hy
    exact (mem_preimage _).2 ⟨hle hy, (mem_preimage _).2 ⟨hRAη h1, (hmap ⟨_, hRAη h1⟩ h1).1⟩⟩

end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.PreimageDomination
