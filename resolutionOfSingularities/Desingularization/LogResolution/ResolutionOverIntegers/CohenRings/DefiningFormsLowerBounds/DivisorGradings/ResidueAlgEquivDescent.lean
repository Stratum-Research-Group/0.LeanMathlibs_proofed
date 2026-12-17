import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.LevelFieldTranscendenceDegree
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.BoundaryIdealAtSuccessorLevel
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.CompatibleGenericPointMembership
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

variable {Λ : Type u} [CommRing Λ] {p e m : ℕ} {t : Fin m → Λ} {S : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.EmbeddedPointData Λ p e t} {XT : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.BlowupTorsorTower S} {c : ℕ} {H : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.BundledBoundaryVariety Λ p t c}

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.ResidueDescent.residueAlgEquiv (xm : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.TowerGenericPoint XT H) (hall : ∀ z, z ∈ xm.η) : H.K ≃ₐ[Λ] XT.KT c :=
  AlgEquiv.ofBijective (xm.ρ.comp (AlgHom.codRestrict (AlgHom.id Λ H.K) xm.η hall))
    ⟨(xm.ρ.comp (AlgHom.codRestrict (AlgHom.id Λ H.K) xm.η hall)).toRingHom.injective, fun y => by
      obtain ⟨x, rfl⟩ := xm.surj y
      exact ⟨x, rfl⟩⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.ResidueDescent.residueAlgEquiv_apply (xm : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.TowerGenericPoint XT H) (hall : ∀ z, z ∈ xm.η) (x : xm.η) : residueAlgEquiv xm hall x = xm.ρ x := by
  rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.ResidueDescent.map_comap_genericPoint_eq_mapSubalgebra (xm : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.TowerGenericPoint XT H) (hall : ∀ z, z ∈ xm.η) (A : Subalgebra Λ H.K) :
    (A.comap xm.η.val).map xm.ρ = mapSubalgebra (residueAlgEquiv xm hall) A := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x, hx, residueAlgEquiv_apply xm hall x⟩
  · rintro ⟨a, ha, rfl⟩
    exact ⟨⟨a, hall a⟩, ha, (residueAlgEquiv_apply xm hall ⟨a, hall a⟩).symm⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.ResidueDescent.mem_level_of_mem_lifts (w₀ : LocalSeminorm Λ S.K) (w' : LocalSeminorm Λ (XT.KT c)) (h : w' ∈ XT.lifts c w₀) : w'.R ∈ (XT.FX c).X := by
  cases c with
  | zero => exact h.1
  | succ i => exact h.1

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.ResidueDescent.descends_of_residueAlgEquiv [IsDomain Λ] [IsLocalRing Λ] [IsNoetherianRing Λ] [CharZero Λ] [Fact p.Prime] {κW : Type u} [Field κW] [CharP κW p] {redW : Λ →+* κW} {sW : Fin e → Λ} {φW : Λ →+* Λ} (hW : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Λ p κW redW sW t φW) (ym : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.EquivariantMapToProductAffineSpace S H) (xm : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.TowerGenericPoint XT H)
    (C : Set (LocalSeminorm Λ S.K)) (hall : ∀ z, z ∈ xm.η)
    (hsnc : ∀ R ∈ H.F.X, IsStrictNormalCrossingsPrincipal (pullback H.F.X H.F.π) R)
    (hπ : ∀ R ∈ H.F.X, ∀ W, (XT.FX c).IsBlowupModel W → mapSubalgebra (residueAlgEquiv xm hall) R ∈ W →
      pullback (XT.FX c).X (XT.FX c).π (mapSubalgebra (residueAlgEquiv xm hall) R) = (residueAlgEquiv xm hall : H.K → XT.KT c) '' pullback H.F.X H.F.π R)
    (hgr : ∀ l, ∀ z ∈ H.F.G.pc l, residueAlgEquiv xm hall z ∈ (XT.FX c).G.pc l)
    (hone : ∀ w₀ ∈ C, ∀ w' ∈ XT.lifts c w₀, (1 : XT.KT c) ∈ (XT.FX c).π w'.R)
    (hlift : ∀ w₀ ∈ C, ∀ w' ∈ XT.lifts c w₀, ∃ wH : LocalSeminorm Λ H.K, wH.R ∈ H.F.X ∧ PointOverResidue xm.η xm.ρ wH w' ∧
      ∃ R ∈ H.F.X, wH.IsCentredAt R) : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.HasSncStructureContainingLifts XT C c := by
  set e := residueAlgEquiv xm hall with hedef
  have hvar := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.varietyProperties Λ hW
  obtain ⟨W, hW, hop⟩ := xm.model
  have hV : normalizedClosure H.F.X xm.η xm.ρ = mapSubalgebra e '' H.F.X := by
    ext S'
    constructor
    · rintro ⟨A, hA, hAX, -, hS'⟩
      rw [map_comap_genericPoint_eq_mapSubalgebra xm hall, normalization_eq_self_of_isNormalAffineChart (isNormalAffineChart_mapSubalgebra e hA), spec_mapSubalgebra] at hS'
      obtain ⟨R, hR, rfl⟩ := hS'
      exact ⟨R, hAX hR, rfl⟩
    · rintro ⟨R, hR, rfl⟩
      obtain ⟨A, hA, hRA, hAX⟩ := hvar.pt H.F.var hR
      refine ⟨A, hA, hAX, fun z _ => hall z, ?_⟩
      rw [map_comap_genericPoint_eq_mapSubalgebra xm hall, normalization_eq_self_of_isNormalAffineChart (isNormalAffineChart_mapSubalgebra e hA)]
      exact mapSubalgebra_mem_spec_mapSubalgebra e hRA
  refine ⟨⟨W, normalizedClosure H.F.X xm.η xm.ρ, hW, hop, ?_, ?_, ?_⟩, ?_⟩
  · show (normalizedClosure H.F.X xm.η xm.ρ).Nonempty
    rw [hV]
    exact ⟨mapSubalgebra e ⊤, Set.mem_image_of_mem _ (hvar.top H.F.var)⟩
  · intro S' hS'
    rw [hV] at hS'
    obtain ⟨R, hR, rfl⟩ := hS'
    obtain ⟨A, hA, hinv, hRA, hAX⟩ := H.F.inv R hR
    refine ⟨mapSubalgebra e A, isNormalAffineChart_mapSubalgebra e hA, isHomogeneous_mapSubalgebra e hgr hinv, mapSubalgebra_mem_spec_mapSubalgebra e hRA, ?_⟩
    rw [spec_mapSubalgebra, hV]
    exact Set.image_mono hAX
  · intro S' hS'
    have hS'W := hop.1 hS'
    rw [hV] at hS'
    obtain ⟨R, hR, rfl⟩ := hS'
    exact isStrictNormalCrossingsPrincipal_mapSubalgebra e (hπ R hR W hW hS'W) (hsnc R hR)
  · intro w₀ hw₀ w' hw'
    refine ⟨mem_level_of_mem_lifts w₀ w' hw', hone w₀ hw₀ w' hw', ?_⟩
    obtain ⟨wH, -, ⟨_, hwR, hwv⟩, R, hR, hc⟩ := hlift w₀ hw₀ w' hw'
    refine ⟨mapSubalgebra e R, ?_, isCentredAt_mapSubalgebra e (by rw [hwR, map_comap_genericPoint_eq_mapSubalgebra xm hall]) (fun y hy => ?_) hc⟩
    · show mapSubalgebra e R ∈ normalizedClosure H.F.X xm.η xm.ρ
      rw [hV]
      exact Set.mem_image_of_mem _ hR
    · have := hwv ⟨y, hall y⟩ hy
      rw [this, ← residueAlgEquiv_apply xm hall]

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.ResidueDescent
