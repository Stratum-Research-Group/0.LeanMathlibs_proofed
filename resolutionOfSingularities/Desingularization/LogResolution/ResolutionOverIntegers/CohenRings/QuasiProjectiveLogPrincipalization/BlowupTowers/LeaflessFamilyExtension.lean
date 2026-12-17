import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.BlowupTowerExistence
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.LevelSpace
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.LevelModels end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.LevelModels

namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.MonomialBoundedness end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.MonomialBoundedness

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls
open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution
open Set Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.LevelModels  Desingularization.LogResolution.Patching Desingularization.Patching
universe u

namespace MonomialBoundedness
open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution 
variable {Λ : Type u} [CommRing Λ] {K : Type u} [Field K] [Algebra Λ K] {F : EquivariantBoundaryVariety Λ K 0}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.MonomialBoundedness.isMonomiallyBoundedAt_iff_isDominatedByMonomials (s : StableModel F) (J : IdealSheaf Λ K) (w : NormSphere F) : IsMonomiallyBoundedAt s J w ↔ IsDominatedByMonomials F s.1 J w.1 := by
  constructor
  · rintro ⟨R, ⟨hR, hg⟩, hc, hT⟩
    exact ⟨R, hR, hg, hc, hT⟩
  · rintro ⟨R, hR, hg, hc, hT⟩
    exact ⟨R, ⟨hR, hg⟩, hc, hT⟩
end MonomialBoundedness

variable {Λ : Type u} [CommRing Λ] [IsLocalRing Λ] {p : ℕ} [Fact p.Prime] {κ : Type u} [Field κ] [CharP κ p]
  {red : Λ →+* κ} {eb mt : ℕ} {sb : Fin eb → Λ} {tb : Fin mt → Λ} {φb : Λ →+* Λ}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.normSphereGermHasLeaflessFamilyExtension_of_dominatingIdeal (hG : ExistsDominatingIdealOnSphereOfInvertible Λ p κ red sb tb φb) : NormSphereGermHasLeaflessFamilyExtension Λ p κ red sb tb φb := by
  intro hD K _ _ _ F h hP hM hX
  have hPG := hG hD K F hX
  clear hX
  revert h hPG
  generalize F.toEquivariantBoundaryVariety = F
  intro h hPG
  intro K₀ ψ a' a I s₀ hK _ hK₀
  obtain ⟨t₀, ht₀, hw⟩ := hPG s₀.1 (I : RationalIdeal F).J s₀.2 (I : RationalIdeal F).hJ
  have hU : @IsOpen (NormSphere F) (NormSphere.topology F) (principalLocusLevelZero (F := F) s₀ (rationalIdealOne hM)) := isOpen_seenLocus _ _
  have hCompactSubsetPrincipalLocus : K₀ ⊆ principalLocusLevelZero (F := F) s₀ (rationalIdealOne hM) := fun w hw' =>
    (germOfNormSphere F h hP hM).see_sub (i := 0) s₀ ψ.num (hK₀ hw').1
  have hone : ∀ u ∈ principalLocusLevelZero (F := F) s₀ (rationalIdealOne hM), IsDominatedByMonomials F s₀.1 unitIdeal (u : NormSphere F).1 := by
    intro u hu
    have h1 : IsMonomiallyBoundedAt s₀ (rationalIdealOne hM).J u := isMonomiallyBoundedAt_of_mem_seenLocus hu
    exact (MonomialBoundedness.isMonomiallyBoundedAt_iff_isDominatedByMonomials s₀ unitIdeal u).1 h1
  let _ : TopologicalSpace (NormSphere F) := NormSphere.topology F
  let t : StableModel F := ⟨t₀, ht₀⟩
  refine ⟨t, ?_, ?_, ?_⟩
  · show K₀ ⊆ principalLocusLevelZero (F := F) t I
    refine hCompactSubsetPrincipalLocus.trans (interior_maximal (fun u hu => ?_) hU)
    have h2 : IsDominatedByMonomials F t₀ (I : RationalIdeal F).J u.1 := (hw u.1 u.2 (hone u hu)).1
    exact (MonomialBoundedness.isMonomiallyBoundedAt_iff_isDominatedByMonomials t (I : RationalIdeal F).J u).2 h2
  · show K₀ ⊆ principalLocusLevelZero (F := F) t (rationalIdealOfModel s₀)
    refine hCompactSubsetPrincipalLocus.trans (interior_maximal (fun u hu => ?_) hU)
    have h2 : IsDominatedByMonomials F t₀ s₀.1 u.1 := (hw u.1 u.2 (hone u hu)).2.1
    exact (MonomialBoundedness.isMonomiallyBoundedAt_iff_isDominatedByMonomials t s₀.1 u).2 h2
  · show K₀ ∩ principalLocusLevelZero (F := F) s₀ I ⊆ principalLocusLevelZero (F := F) s₀ (rationalIdealOfModel t)
    refine inter_subset_right.trans (interior_maximal (fun u hu => ?_) (isOpen_seenLocus (F := F) s₀ I))
    have hu1 : u ∈ principalLocusLevelZero (F := F) s₀ (rationalIdealOne hM) := (germOfNormSphere F h hP hM).see_sub (i := 0) s₀ I hu
    have h3 : IsMonomiallyBoundedAt s₀ (I : RationalIdeal F).J u := isMonomiallyBoundedAt_of_mem_seenLocus hu
    have h4 : IsDominatedByMonomials F s₀.1 t₀ u.1 := (hw u.1 u.2 (hone u hu1)).2.2 ((MonomialBoundedness.isMonomiallyBoundedAt_iff_isDominatedByMonomials s₀ (I : RationalIdeal F).J u).1 h3)
    exact (MonomialBoundedness.isMonomiallyBoundedAt_iff_isDominatedByMonomials s₀ t₀ u).2 h4

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls
