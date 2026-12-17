import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.GaussPoint
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricExtensionRestriction
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.UntiltPoint
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.FrameOverSncBase
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.RadiusTorsorFrames
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.EquivariantMoves
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.FrobeniusLiftBase
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.UntiltSeminorms.InvertibleBoundaryVariety
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.ChartRestriction end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.ChartRestriction
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.RestrictedUntiltPoint
open Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent 
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart  Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
universe u

section
variable {k K K' : Type u} [CommRing k] [Field K] [Algebra k K] [Field K'] [Algebra k K'] [Algebra K K']
  [IsScalarTower k K K']
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {V : PerfectCompleteValuation p O} {m : ℕ} {t : Fin m → k}

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.RestrictedUntiltPoint.restrictionAlgHom (P' : UntiltPoint V k K' t) : comapBase (K := K) P'.R →ₐ[k] P'.R :=
  AlgHom.codRestrict ((IsScalarTower.toAlgHom k K K').comp (comapBase (K := K) P'.R).val) P'.R (fun x => x.2)

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.RestrictedUntiltPoint.restrictUntiltPoint (P' : UntiltPoint V k K' t) : UntiltPoint V k K t where
  ξ := P'.ξ
  dist := P'.dist
  R := comapBase P'.R
  η := P'.η.comp (restrictionAlgHom (K := K) P').toRingHom
  ker := by
    intro x
    rw [RingHom.comp_apply, P'.ker]
    exact not_congr (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricExtensionTube.isUnitIn_comapBase_iff (R' := P'.R) (x := (x : K))).symm
  adm := fun i => by
    show untiltFieldNorm V P'.ξ (P'.η ((restrictionAlgHom (K := K) P') (algebraMap k _ (t i)))) < 1
    rw [AlgHom.commutes]; exact P'.adm i
  bdd := fun c => by
    show untiltFieldNorm V P'.ξ (P'.η ((restrictionAlgHom (K := K) P') (algebraMap k _ c))) ≤ 1
    rw [AlgHom.commutes]; exact P'.bdd c
end

variable (k : Type u) [CommRing k]

def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.RestrictedUntiltPoint.RestrictionOfOpenMoveMemTube [IsLocalRing k] : Prop := ∀ (K K' : Type u) [Field K] [Algebra k K] [FaithfulSMul k K] [Field K'] [Algebra k K'] [FaithfulSMul k K']
  [Algebra K K'] [IsScalarTower k K K'] (p : ℕ) [Fact p.Prime] (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p]
  (V : PerfectCompleteValuation p O) (κ : Type u) [Field κ] [CharP κ p] (red : k →+* κ) (e mt : ℕ) (s : Fin e → k)
  (t : Fin mt → k) (φ : k →+* k), Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase k p κ red s t φ → MonicPolynomialsHaveRoots V → UntiltFieldIsValued V →
  ∀ (F₀ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.InvertibleBoundaryVariety k K 0 p t) (N : ℕ) (l : ℕ) (X' : FrameOverBase F₀.toEquivariantBoundaryVariety l K') (XB : FrameOverBase F₀.toEquivariantBoundaryVariety 0 K), IsBase F₀.toEquivariantBoundaryVariety (some N) →
  TubeCoveredByUntiltPoints V t X'.F → TubeCoveredByUntiltPoints V t XB.F →
  ∀ P' Q' : UntiltPoint V k K' t, IsMove (some N) X' P' Q' true → restrictUntiltPoint (K := K) P' ∈ untiltTube (V := V) (t := t) XB.F XB.F.X →
    restrictUntiltPoint (K := K) Q' ∈ untiltTube (V := V) (t := t) XB.F XB.F.X

def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.RestrictedUntiltPoint.OpenMoveLiftsAlongRestriction [IsLocalRing k] : Prop := ∀ (K K' : Type u) [Field K] [Algebra k K] [FaithfulSMul k K] [Field K'] [Algebra k K'] [FaithfulSMul k K']
  [Algebra K K'] [IsScalarTower k K K'] (p : ℕ) [Fact p.Prime] (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p]
  (V : PerfectCompleteValuation p O) (κ : Type u) [Field κ] [CharP κ p] (red : k →+* κ) (e mt : ℕ) (s : Fin e → k)
  (t : Fin mt → k) (φ : k →+* k), Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase k p κ red s t φ → MonicPolynomialsHaveRoots V → UntiltFieldIsValued V →
  ∀ (F₀ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.InvertibleBoundaryVariety k K 0 p t) (N : ℕ) (l : ℕ) (X' : FrameOverBase F₀.toEquivariantBoundaryVariety l K') (XB : FrameOverBase F₀.toEquivariantBoundaryVariety 0 K), IsBase F₀.toEquivariantBoundaryVariety (some N) →
  TubeCoveredByUntiltPoints V t X'.F → TubeCoveredByUntiltPoints V t XB.F →
  ∀ (P' : UntiltPoint V k K' t) (Q : UntiltPoint V k K t), P' ∈ untiltTube (V := V) (t := t) X'.F X'.F.X → IsMove (some N) XB (restrictUntiltPoint (K := K) P') Q true →
    ∃ Q' : UntiltPoint V k K' t, IsMove (some N) X' P' Q' true ∧ ∀ f : K, Q'.seminorm (algebraMap K K' f) = Q.seminorm f

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.RestrictedUntiltPoint
