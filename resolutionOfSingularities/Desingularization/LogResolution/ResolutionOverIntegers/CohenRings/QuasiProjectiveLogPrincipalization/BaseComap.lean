import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.PullToExtensionIdealNorm
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.GermBaseDefs
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.CubeTowerSuccessor
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.MonomialAtConditions
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NormSphereAxioms end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NormSphereAxioms
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.CubeExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.CubeExtension

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.BaseGermAxioms
open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NormSphereAxioms
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.CubeExtension  Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Set
universe u

section
variable {k K : Type u} [CommRing k] [HasBoundaryVarietyAxioms k] [Field K] [Algebra k K]
  [FaithfulSMul k K] {F₀ : EquivariantBoundaryVariety k K 0} (T : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.CubeTower F₀) (i : ℕ)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.BaseGermAxioms.exists_dominates_comapBase {R₁ : Subalgebra k (T.Kf i)} (hR₁ : R₁ ∈ (T.X' i).F.X) :
    ∃ R₀ ∈ F₀.X, Dominates (comapBase (K := K) R₁) R₀ := by
  have := faithfulSMul_field T i
  obtain ⟨I0, -, -, -, hopen⟩ := (T.X' i).exists_isOpenSubspace_normalizedBlowup
  obtain ⟨R'', hR'', -, -, -, A', -, hspec, hdom⟩ := hopen.1 hR₁
  obtain ⟨A, -, hAX, hA⟩ := hR''
  have hle : A ≤ comapBase (K := K) R₁ := fun a ha =>
    hdom.1 (le_of_mem_spec hA (Algebra.subset_adjoin (Or.inl ⟨a, ha, rfl⟩)))
  obtain ⟨B₁, -, hB₁, -⟩ := (HasBoundaryVarietyAxioms.var (k := k)).pt (T.X' i).F.var hR₁
  have hloc : IsLocalSubalgebra R₁ := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.CoherentIdeal.isLocalSubalgebra_of_mem_spec (HasBoundaryVarietyAxioms.base (k := k)) hB₁
  obtain ⟨R₀, ⟨hR₀A, hd₀⟩, -⟩ := (HasBoundaryVarietyAxioms.base (k := k)).centre (isLocalSubalgebra_comapBase hloc) hle
  exact ⟨R₀, hAX hR₀A, hd₀⟩

end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.BaseGermAxioms
