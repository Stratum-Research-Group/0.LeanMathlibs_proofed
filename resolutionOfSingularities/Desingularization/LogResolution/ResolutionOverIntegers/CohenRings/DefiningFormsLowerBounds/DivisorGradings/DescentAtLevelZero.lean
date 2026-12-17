import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.BaseDatum
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.DescentAtSuccessorLevel
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.ResidueAlgEquivDescent
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.BoundaryIdealAtSuccessorLevel
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.LevelFieldTranscendenceDegree
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.CompatibleGenericPointMembership
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.GeneralizationOfVanishingForms
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.DefiningForms
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.NextFrameWithOrder
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.GenericPointCriterion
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

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.ResidueDescent.descends_zero [IsDomain Λ] [IsLocalRing Λ] [IsNoetherianRing Λ] [CharZero Λ] [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.BaseDatum.HasBaseDatum Λ] [Fact p.Prime] {κW : Type u} [Field κW] [CharP κW p] {redW : Λ →+* κW} {sW : Fin e → Λ} {φW : Λ →+* Λ}
    (hFrobeniusLiftBase : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Λ p κW redW sW t φW) (XT : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.BlowupTorsorTower S)
    (H : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.BundledBoundaryVariety Λ p t 0) (ym : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.EquivariantMapToProductAffineSpace S H) (xm : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.TowerGenericPoint XT H) (C : Set (LocalSeminorm Λ S.K)) (hC : S.IsNhd C)
    (hsnc : ∀ R ∈ H.F.X, IsStrictNormalCrossingsPrincipal (pullback H.F.X H.F.π) R)
    (hag : ∀ x : S.e.η, ∃ hx : (x : S.KY) ∈ ym.η, ∃ hy : ym.ρ ⟨x, hx⟩ ∈ xm.η,
      xm.ρ ⟨_, hy⟩ = XT.toLevelField 0 (S.e.ρ x))
    (hlift : ∀ w₀ ∈ C, ∀ w' ∈ XT.lifts 0 w₀, ∃ wH : LocalSeminorm Λ H.K, wH.R ∈ H.F.X ∧ PointOverResidue xm.η xm.ρ wH w' ∧
      ∃ R ∈ H.F.X, wH.IsCentredAt R)
    (hη : ym.η = S.e.η) : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.HasSncStructureContainingLifts XT C 0 := by
  have hall := forall_mem_genericPoint_of_compatible ym xm hη hag (fun i => i.elim0)
  set e := residueAlgEquiv xm hall with hedef
  have hle : ym.η ≤ S.e.η := hη ▸ le_rfl
  have hle' : S.e.η ≤ ym.η := hη ▸ le_rfl
  have heρ : ∀ y : ym.η, e (ym.ρ y) = XT.base (S.e.ρ (Subalgebra.inclusion hle y)) := by
    intro y
    obtain ⟨hx, hy, h⟩ := hag (Subalgebra.inclusion hle y)
    rw [← residueAlgEquiv_apply xm hall ⟨_, hy⟩] at h
    exact h
  have hidl := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.BaseDatum.idealSheafProperties Λ
  have hB := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.BaseDatum.chartAxioms Λ
  apply descends_of_residueAlgEquiv hFrobeniusLiftBase ym xm C hall hsnc _ _ _ hlift
  · intro R hR W hW hRW
    rw [hidl.pull_self H.F.var H.F.idl hR, ym.πeq R hR, pullbackAlong, ← spanIn_mapSubalgebra_image]
    set R₁ := mapSubalgebra e R with hR₁
    unfold pullback
    apply Set.Subset.antisymm
    · apply RadiusTorsor.spanIn_subset_spanIn
      rintro f ⟨R₀, hR₀, hdom, hf⟩
      rw [XT.π0 R₀ hR₀] at hf
      obtain ⟨g, hg, rfl⟩ := hf
      have hR₂le : mapSubalgebra XT.base (R₀.comap XT.base.toAlgHom) ≤ R₁ := by
        rw [comap_eq_mapSubalgebra_symm]
        have := mapSubalgebra_symm_mapSubalgebra XT.base.symm R₀
        rw [AlgEquiv.symm_symm] at this
        rw [this]; exact hdom.1
      have key : (XT.base : S.K → XT.KT 0) '' {g' | ∃ RX ∈ S.F.X, Dominates (R₀.comap XT.base.toAlgHom) RX ∧
          g' ∈ S.F.π RX} ⊆ (e : H.K → XT.KT 0) '' {z | ∃ x : ym.η, ∃ RY ∈ S.FY.X, RY ≤ ym.η ∧
          (x : S.KY) ∈ S.FY.π RY ∧ (∀ y : ym.η, (y : S.KY) ∈ RY → ym.ρ y ∈ R) ∧ z = ym.ρ x} := by
        rintro _ ⟨g', ⟨RX, hRX, hd, hg'⟩, rfl⟩
        obtain ⟨RY, hRY, hRYη, rfl⟩ := (S.e.pts RX).1 hRX
        rw [S.e.π_eq RY hRY hRYη] at hg'
        obtain ⟨x, hx, rfl⟩ := hg'
        refine ⟨ym.ρ ⟨x, hle' x.2⟩, ⟨⟨x, hle' x.2⟩, RY, hRY, hRYη.trans hle', hx, ?_, rfl⟩, ?_⟩
        · intro y hy
          rw [← apply_mem_mapSubalgebra_iff e, heρ]
          have h2 : S.e.ρ (Subalgebra.inclusion hle y) ∈ (RY.comap S.e.η.val).map S.e.ρ := ⟨_, hy, rfl⟩
          exact hdom.1 (hd.1 h2)
        · rw [heρ]; rfl
      exact RadiusTorsor.spanIn_mono hR₂le key (image_spanIn_subset_spanIn_mapSubalgebra XT.base _ _ ⟨g, hg, rfl⟩)
    · apply RadiusTorsor.spanIn_subset_spanIn
      rintro _ ⟨z, ⟨x, RY, hRY, hRYη, hx, hRYR, rfl⟩, rfl⟩
      obtain ⟨J, -, hWeq⟩ := hW
      rw [hWeq] at hRW
      obtain ⟨R₀, hR₀, -, -, -, -, -, -, hdom⟩ := hRW
      have hR₂ : R₀.comap XT.base.toAlgHom ∈ normalizedBlowup S.F.X S.F.π := (XT.pts0 R₀).1 hR₀
      obtain ⟨RX', hRX', -, -, -, -, -, -, hdom'⟩ := hR₂
      have hRYe : RY ≤ S.e.η := hRYη.trans hle
      have hRX : (RY.comap S.e.η.val).map S.e.ρ ∈ S.F.X := (S.e.pts _).2 ⟨RY, hRY, hRYe, rfl⟩
      have hSK : IsLocalSubalgebra (R₁.comap XT.base.toAlgHom) := by
        rw [comap_eq_mapSubalgebra_symm, hR₁, mapSubalgebra_trans]
        exact isLocalSubalgebra_mapSubalgebra _ (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ModelProperties.isLocalSubalgebra_of_isNormalVariety hB H.F.var hR)
      have hRXSK : (RY.comap S.e.η.val).map S.e.ρ ≤ R₁.comap XT.base.toAlgHom := by
        rintro _ ⟨y, hy, rfl⟩
        show XT.base (S.e.ρ y) ∈ R₁
        have := (apply_mem_mapSubalgebra_iff e).2 (hRYR ⟨y, hle' y.2⟩ hy)
        rw [heρ] at this; exact this
      have hdSK : Dominates (R₁.comap XT.base.toAlgHom) RX' := by
        have h3 : Dominates (R₁.comap XT.base.toAlgHom) (R₀.comap XT.base.toAlgHom) := by
          rw [comap_eq_mapSubalgebra_symm, comap_eq_mapSubalgebra_symm]; exact dominates_mapSubalgebra _ hdom
        exact RadiusTorsor.dominates_trans h3 hdom'
      have hRXle := le_of_dominates S.F.var hRX hRX' hSK hRXSK hdSK
      have hxπ : S.e.ρ (Subalgebra.inclusion hle x) ∈ S.F.π ((RY.comap S.e.η.val).map S.e.ρ) := by
        rw [S.e.π_eq RY hRY hRYe]; exact ⟨_, hx, rfl⟩
      have hxπ' : S.e.ρ (Subalgebra.inclusion hle x) ∈ S.F.π RX' := by
        rw [hidl.gen S.F.var S.F.idl hRX hRX' hRXle]; exact Submodule.subset_span hxπ
      apply Submodule.subset_span
      refine ⟨R₀, hR₀, hdom, ?_⟩
      rw [XT.π0 R₀ hR₀]
      exact ⟨_, Submodule.subset_span ⟨RX', hRX', hdom', hxπ'⟩, (heρ x).symm⟩
  · intro l z _
    rw [Subsingleton.elim l 0]; exact mem_piece_zero_of_trivial_grading _ _
  · intro w₀ hw₀ w' hw'
    obtain ⟨hR, hRe, -⟩ := hw'
    rw [XT.π0 _ hR]
    refine ⟨1, ?_, map_one _⟩
    have h1 : w'.R.comap XT.base.toAlgHom = w₀.R := by
      rw [hRe]; exact Subalgebra.comap_map_eq_self_of_injective XT.base.injective _
    rw [h1]
    have htube := (hC.1 hw₀).1
    exact Submodule.subset_span ⟨w₀.R, htube.1, RadiusTorsor.dominates_refl _, htube.2.1⟩

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.ResidueDescent
