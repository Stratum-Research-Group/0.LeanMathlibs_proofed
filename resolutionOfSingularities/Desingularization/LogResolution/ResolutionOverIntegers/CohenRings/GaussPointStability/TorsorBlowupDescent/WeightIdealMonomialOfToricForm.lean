import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.TorsorBlowups.TorsorCoordinate
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.TorsorBlowupDescent.WeightIdealMonomiality
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.TorsorBlowupToricForm end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.TorsorBlowupToricForm
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.TorsorBlowupToricForm.BihomogeneousDegreePieces end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.TorsorBlowupToricForm.BihomogeneousDegreePieces
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.EquivariantSlice end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.EquivariantSlice
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.EquivariantSlice.WeightIdealMonomiality
open Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.TorsorBlowupToricForm Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.TorsorBlowupToricForm.BihomogeneousDegreePieces
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.TorsorBlowupToricForm Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.EquivariantSlice
universe u

variable (k : Type u) [CommRing k] [IsLocalRing k]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.EquivariantSlice.WeightIdealMonomiality.weightIdealMonomialOnTorsorBlowup_of_localToricForm (hVar : VarietyProperties k) (hIdealSheafProperties : IdealSheafProperties k) (hNormalizedBlowupProperties : NormalizedBlowupProperties k) (hTL : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.EquivariantSlice.TorsorBlowupHasLocalToricForm k) (hTC : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.EquivariantSlice.MonomialEqUnitMulHomogeneous k) :
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.EquivariantSlice.WeightIdealMonomialOnTorsorBlowup k := by
  intro p _ κ _ _ red ee mt sb t ph hW0 hpu K K' _ _ _ _ _ _ _ _ j F W Vt Nn Dd r T F' mp hS l R' hR'
  have : IsNoetherianRing k := hW0.isNoetherianRing_of_frobeniusLiftBase
  obtain ⟨-, hPt, -⟩ := exists_radiusTorsorChartData_of_mem_normalizedBlowup hVar hIdealSheafProperties hNormalizedBlowupProperties hS hR'
  obtain ⟨hTt, hTa, -, -, -, hup, hTd, -⟩ := hS.2.2.2.2.2.2.2.1
  by_cases h1 : (1 : K') ∈ pullback F'.X F'.π R'
  · have hTUnit := isUnitIn_torsorCoordinate_of_one_mem_pullback hVar hIdealSheafProperties hNormalizedBlowupProperties hS hR' h1
    have hzp : ∀ z : ℤ, T ^ z ∈ R' := by
      intro z
      rcases Int.eq_nat_or_neg z with ⟨m, rfl | rfl⟩
      · rw [zpow_natCast]; exact pow_mem hTUnit.1 m
      · rw [zpow_neg, zpow_natCast, ← inv_pow]; exact pow_mem hTUnit.2.2 m
    have hTl : T ^ l ∈ weightIdeal F'.G l R' ∩ boundaryMonoid (pullback F'.X F'.π) R' := by
      refine ⟨Submodule.subset_span ⟨hzp l, 0, zpow_mem_piece_snoc hTd l⟩, hzp l, zpow_ne_zero _ hTUnit.2.1, fun f hf => ?_⟩
      obtain ⟨m₁, -, -, hr1, -⟩ := exists_radicalIn_generators_of_mem_normalizedBlowup hVar hIdealSheafProperties hNormalizedBlowupProperties hS hR'
      have hfR : f ∈ R' := (hr1 hf).1
      refine ⟨hfR, 1, mem_spanIn_singleton.2 ⟨f * T ^ (-l), mul_mem hfR (hzp _), ?_⟩⟩
      rw [pow_one, mul_assoc, ← zpow_add₀ hTUnit.2.1, neg_add_cancel, zpow_zero, mul_one]
    refine Set.Subset.antisymm ?_ ?_
    · intro x hx
      refine (Submodule.span_le (p := Submodule.span R' (weightIdeal F'.G l R' ∩ boundaryMonoid (pullback F'.X F'.π) R'))).2 ?_ hx
      rintro f ⟨hfR, -⟩
      have e : f = f * T ^ (-l) * T ^ l := by
        rw [mul_assoc, ← zpow_add₀ hTUnit.2.1, neg_add_cancel, zpow_zero, mul_one]
      rw [e]
      exact Submodule.smul_mem _ (⟨f * T ^ (-l), mul_mem hfR (hzp _)⟩ : R') (Submodule.subset_span hTl)
    · intro x hx
      exact (Submodule.span_le.2 (by intro y hy; exact hy.1)) hx
  · obtain ⟨R₀, hR₀, hle, hTR, hML⟩ := hTL p κ red ee mt sb t ph hW0 hpu K K' j F W Vt Nn Dd r T F' mp hS R' hR' h1
    have hML' := isLocalToricForm_of_eq_unit_mul (Gh := {h : K | (∃ d, h ∈ F.G.pc d) ∧ h ∈ boundaryMonoid (pullback F.X F.π) R₀}) hle
      (fun m hm => by
        obtain ⟨w, h, hw, hd, rfl⟩ := hTC p κ red ee mt sb t ph hW0 hpu K j F W Vt hS.1 hS.2.1 hS.2.2.2.1 hS.2.2.2.2.1 R₀ hR₀ m hm
        have hhR : h ∈ R₀ := by
          have : h = w⁻¹ * (w * h) := by rw [← mul_assoc, inv_mul_cancel₀ hw.2.1, one_mul]
          rw [this]; exact mul_mem hw.2.2 hm.1
        exact ⟨w, h, hw, ⟨hd, mem_boundaryMonoid_of_mul_eq hhR hw.1 hm (mul_comm _ _)⟩, rfl⟩) hML
    exact weightIdealMonomialOfMonomialsOfLe k K K' j F.G F'.G T (pullback F'.X F'.π) R₀ R' {h : K | (∃ d, h ∈ F.G.pc d) ∧ h ∈ boundaryMonoid (pullback F.X F.π) R₀} hTt hTa hup hTd hPt
      (fun h hh => ⟨hh.1, map_mem_boundaryMonoid_of_mem_normalizedBlowup hVar hIdealSheafProperties hNormalizedBlowupProperties hS hR' hR₀ hle hh.2⟩) (torsorCoordinate_mem_boundaryMonoid hVar hIdealSheafProperties hNormalizedBlowupProperties hS hR' hTR) hle hML' l

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.EquivariantSlice.WeightIdealMonomiality
