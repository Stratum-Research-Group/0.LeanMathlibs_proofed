import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.MonomialAtBoundary
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.PulledCoordinateIdeal
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NormSphereAxioms end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NormSphereAxioms
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.CubeExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.CubeExtension

namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NormSphereGermAxioms end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NormSphereGermAxioms
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.PrincipalBoundaryGermAxioms end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.PrincipalBoundaryGermAxioms
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.BaseGermAxioms
open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NormSphereAxioms
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.CubeExtension  Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NormSphereGermAxioms  Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Set
open Classical
universe u

section
variable {k K : Type u} [CommRing k] [HasBoundaryVarietyAxioms k] [Field K] [Algebra k K]
  [FaithfulSMul k K] {B : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SncBase k K} (T : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.CubeTower B.F)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.BaseGermAxioms.exists_coordIdeal_eq_spanIn_radicalIn : ∀ (i : ℕ) (l : Fin i), ∀ R ∈ (T.X' i).F.X, ∃ γ, γ ≠ 0 ∧ γ ∈ R ∧ coordIdeal T i l R = spanIn R {γ} ∧
    (T.X' i).F.π R ⊆ radicalIn R {γ}
  | 0, l => l.elim0
  | i+1, l => by
    have := faithfulSMul_field T i
    have := faithfulSMul_field T (i+1)
    intro R' hR'
    have hR'c : R' ∈ cube (T.X' i).F.X (T.X' i).F.π 1 (T.μ i) := T.isCube i ▸ hR'
    obtain ⟨-, R₁, hR₁, hd₁, huniq⟩ := toricExtensionDominatesUnique k (HasBoundaryVarietyAxioms.base (k := k)) (HasBoundaryVarietyAxioms.var (k := k)) (T.Kf i) i (T.X' i).F 1 one_pos
      (T.Kf (i+1)) (T.μ i) (transcendental_cubeVariable T i) (adjoin_cubeVariable_eq_top T i) R' hR'c
    have hJ : (T.X' i).F.π R₁ = spanIn R₁ ((T.X' i).F.π R₁) :=
      ((HasBoundaryVarietyAxioms.idls (k := k)).at_pt (isOpenSubspace_self (T.X' i).F.var) (T.X' i).F.idl hR₁).2.1.symm
    have hπ' : (T.X' (i+1)).F.π R' = spanIn R' (algebraMap (T.Kf i) (T.Kf (i+1)) '' (T.X' i).F.π R₁) := by
      rw [boundaryIdeal_succ_eq_pullToExtension T i R' hR', ToricExtensionNormalizedBlowup.pullToExtension_eq_of_dominates_unique hR₁ hd₁ huniq hJ]
    induction l using Fin.lastCases with
    | last =>
      simp only [coordIdeal, Fin.lastCases_last]
      refine ⟨T.μ i, fun h => (transcendental_cubeVariable T i) (h ▸ isAlgebraic_zero), generator_mem_of_mem_cube hR'c, rfl, ?_⟩
      rw [boundaryIdeal_succ_eq_pullToExtension T i R' hR']
      intro x hx
      refine spanIn_subset_radicalIn ?_ hx
      rintro _ ⟨f, ⟨R, hR, hd, hf⟩, rfl⟩
      refine ⟨hd.1 ((HasBoundaryVarietyAxioms.idls (k := k)).at_pt (isOpenSubspace_self (T.X' i).F.var) (T.X' i).F.idl hR |>.1 hf), 1, ?_⟩
      apply hR'c.2
      rw [← map_pow]
      apply Submodule.subset_span
      refine ⟨f ^ 1, ⟨R, hR, hd, ?_⟩, rfl⟩
      exact Submodule.pow_mem_pow _ (Submodule.subset_span hf) 1
    | cast l =>
      simp only [coordIdeal, Fin.lastCases_castSucc]
      obtain ⟨γ, hγ0, hγR, hγ, hπγ⟩ := exists_coordIdeal_eq_spanIn_radicalIn i l R₁ hR₁
      refine ⟨algebraMap (T.Kf i) (T.Kf (i+1)) γ, (map_ne_zero _).2 hγ0, hd₁.1 hγR, ?_, ?_⟩
      · rw [ToricExtensionNormalizedBlowup.pullToExtension_eq_of_dominates_unique hR₁ hd₁ huniq hγ, Set.image_singleton]
      · rw [hπ']
        refine spanIn_subset_radicalIn ?_
        rintro _ ⟨f, hf, rfl⟩
        obtain ⟨hfR, n, hn⟩ := hπγ hf
        refine ⟨hd₁.1 hfR, n, ?_⟩
        rw [← map_pow]
        have := algebraMap_mem_spanIn_image (R' := R') (fun a ha => hd₁.1 ha) hn
        rwa [Set.image_singleton] at this
end

section
variable (k : Type u) [CommRing k] [IsLocalRing k] (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p]
  (red : k →+* κ) {eb nb : ℕ} (sb : Fin eb → k) (tb : Fin nb → k) (φ : k →+* k)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.BaseGermAxioms.monomialAtCoordinateOfMonomialAtOne : MonomialAtCoordinateOfMonomialAtOne k p κ red sb tb φ := by
  intro hR K _ _ _ O _ _ _ V B T _ _ i s l w h
  have := hasBoundaryVariety_of_frobeniusLiftBase hR
  have := faithfulSMul_field T i
  exact isSeenMonomiallyAt_of_principal_generators (HasBoundaryVarietyAxioms.valuation_point (k := k)) (T.X' i).F (exists_coordIdeal_eq_spanIn_radicalIn T i l) w.2 h
end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.BaseGermAxioms
