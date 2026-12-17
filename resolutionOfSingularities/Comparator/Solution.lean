import Comparator.Statements
import Verification.FormalConjecturesResolution
import Desingularization.Main
import Desingularization.HironakaResolution.Blowup.BlowupIntegral
import Desingularization.Theorems.SingularLocus

open CategoryTheory

universe u

namespace AlgebraicGeometry

theorem resolution_of_singularities (k : Type u) [Field k] [PerfectField k] (p : ℕ)
    [Fact p.Prime] [CharP k p] {X : Scheme.{u}} (sX : Scheme.Hom X (Spec (.of k))) [IsIntegral X]
    [LocallyOfFiniteType sX] [QuasiCompact sX] [IsSeparated sX] :
    Scheme.HasResolution sX :=
  FormalConjecturesResolution.resolution_of_singularities k p sX

theorem resolution_of_singularities_over_integers {X : Scheme.{u}}
    (sX : Scheme.Hom X (Spec (.of (ULift.{u} ℤ)))) [IsIntegral X]
    [LocallyOfFiniteType sX] [QuasiCompact sX] [IsSeparated sX] :
    X.HasRegularResolution := by
  letI : IsNoetherianRing (ULift.{u} ℤ) := isNoetherianRing_of_ringEquiv ℤ ULift.ringEquiv.symm
  haveI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian sX
  obtain ⟨S, J, W, π, hS, hJ, hbl, hproper, hreg, -⟩ :=
    Desingularization.resolutionInt X sX
  have hJ' : (J.support : Set X) ≠ Set.univ := by
    intro he
    have hη : genericPoint X ∈ (J.support : Set X) := by rw [he]; exact Set.mem_univ _
    have hsing : genericPoint X ∈ Desingularization.singularLocus X := hS ▸ hJ hη
    exact hsing (Desingularization.isRegularLocalRing_stalk_genericPoint X)
  obtain ⟨hW, U, hU, hpre, hiso⟩ :=
    Desingularization.Blowup.isIntegral_and_exists_dense_isIso_restrict X W π J hbl hJ'
  refine ⟨W, π, hW, hproper, hreg, ⟨⟨π ⁻¹ᵁ U, hpre, U, hU, asIso (π ∣_ U)⟩, ?_⟩⟩
  simp [Scheme.PartialIso.IsOver]

end AlgebraicGeometry
