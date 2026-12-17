import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.DivisorPointCoordinates
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.DivisorConstruction
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.GaussExtension
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.DefiningForms
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.ImageInResidueFieldPreimage
import Desingularization.LogResolution.ResolutionOverIntegers.Complements.LogCoordinateCharts.GenericAndBasePoints
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BoundaryVarietyDefiningForms
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.FrobeniusLiftBase
import Desingularization.LogResolution.ResolutionOverIntegers.Complements.LogCoordinateCharts.DivisorData
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.DominatingLocalSubalgebra end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.DominatingLocalSubalgebra
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.ResidueToTorsorField
open Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.DominatingLocalSubalgebra
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
universe u

variable {Λ : Type u} [CommRing Λ] {p e m : ℕ} {t : Fin m → Λ}

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.ResidueToTorsorField.ambientToTorsorField (D : DivisorConstructionData Λ p e t) : D.ym.η →ₐ[Λ] D.Hp.K := (IsScalarTower.toAlgHom Λ D.H.K D.Hp.K).comp D.ym.ρ

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.ResidueToTorsorField.residueToTorsorField_apply (D : DivisorConstructionData Λ p e t) (x : D.ym.η) : ambientToTorsorField D x = algebraMap D.H.K D.Hp.K (D.ym.ρ x) := rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.ResidueToTorsorField.residueToTorsorField_eq_zero_iff (D : DivisorConstructionData Λ p e t) (x : D.ym.η) : ambientToTorsorField D x = 0 ↔ ¬ IsUnitIn D.ym.η (x : D.S.KY) := by
  rw [residueToTorsorField_apply, map_eq_zero_iff _ (algebraMap D.H.K D.Hp.K).injective]
  exact D.ym.ker x

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.ResidueToTorsorField.isLocalSubalgebra_divisorPoint (hB : ChartAxioms Λ) {D : DivisorConstructionData Λ p e t} (P : DivisorPointData D) : IsLocalSubalgebra P.η := isLocalSubalgebra_of_mem_normalizedBlowup hB P.ηmem

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.ResidueToTorsorField.dominates_preimage_divisorPoint {D : DivisorConstructionData Λ p e t} (P : DivisorPointData D) : Dominates (preimage D.ym.η (ambientToTorsorField D) P.η) P.ηY := by
  refine ⟨fun y hy => ?_, fun y hy => ?_⟩
  · obtain ⟨h, _⟩ := P.ρYeq ⟨y, hy⟩
    exact mem_preimage ⟨y, P.ηYle hy⟩ h
  · obtain ⟨h, hρ⟩ := P.ρYeq ⟨y, hy.1⟩
    have h0 : P.ρY ⟨y, hy.1⟩ = 0 := (P.ρYker _).2 hy.2
    refine ⟨mem_preimage ⟨y, P.ηYle hy.1⟩ h, fun hu => ?_⟩
    have hu' := (isUnitIn_preimage_iff (residueToTorsorField_eq_zero_iff D) ⟨y, P.ηYle hy.1⟩ h).1 hu
    rw [h0] at hρ
    exact ((P.ker _).1 hρ.symm) hu'

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.ResidueToTorsorField.le_basePoint_of_map_mem_divisorPoint (hB : ChartAxioms Λ) (hV : VarietyProperties Λ) {D : DivisorConstructionData Λ p e t} (P : DivisorPointData D) {RY : Subalgebra Λ D.S.KY}
    (hRY : RY ∈ D.S.FY.X) (hle : RY ≤ D.ym.η)
    (himg : ∀ x : D.ym.η, (x : D.S.KY) ∈ RY → algebraMap D.H.K D.Hp.K (D.ym.ρ x) ∈ P.η) : RY ≤ P.ηY :=
  le_of_dominates hB hV D.S.FY.var P.ηYmem hRY (isLocalSubalgebra_preimage (residueToTorsorField_eq_zero_iff D) (isLocalSubalgebra_divisorPoint hB P)) (dominates_preimage_divisorPoint P)
    (fun y hy => mem_preimage ⟨y, hle hy⟩ (himg _ hy))

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.ResidueToTorsorField.mem_space_and_one_mem_boundaryIdeal_of_isUnitIn (hB : ChartAxioms Λ) (hV : VarietyProperties Λ) (D : DivisorConstructionData Λ p e t) {R₀ R₂ : Subalgebra Λ D.Hp.K} {f : D.Hp.K} (h0 : R₀ ∈ D.blowupSpace)
    (h2 : R₂ ∈ D.Hp.F.X) (h20 : R₂ ≤ R₀) (hf : f ∈ D.Hp.F.π R₂) (hfu : IsUnitIn R₀ f) :
    R₀ ∈ D.Hp.F.X ∧ (1 : D.Hp.K) ∈ D.Hp.F.π R₀ := by
  obtain ⟨R₃, h3, jj, hjj, hj0, A, hA, hsp, hd⟩ := (h0 : R₀ ∈ normalizedBlowup D.Hp.F.X D.JJ)
  have hloc0 : IsLocalSubalgebra R₀ := (hB.spec_iff.1 hsp).1
  have h23 : R₂ ≤ R₃ := le_of_dominates hB hV D.Hp.F.var h3 h2 hloc0 hd h20
  obtain ⟨A2, hA2, hR2A2, hA2W⟩ := hV.pt D.Hp.F.var h2
  have h3A2 : R₃ ∈ spec A2 := hV.chart_mem D.Hp.F.var hA2W h3 ((le_of_mem_spec_of_chartAxioms hB hR2A2).trans h23)
  obtain ⟨S2, _, S2A, _, hS2⟩ := D.Hp.F.idl A2 hA2 hA2W
  have hfR2 : f ∈ spanIn R₂ S2 := by rw [← hS2 R₂ hR2A2]; exact hf
  have hf3 : f ∈ spanIn R₃ S2 := mem_spanIn_of_le_of_mem h23 hfR2
  have hfmem3 : f ∈ R₃ := spanIn_subset (fun x hx => le_of_mem_spec_of_chartAxioms hB h3A2 (S2A hx)) hf3
  have hfu3 : IsUnitIn R₃ f := isUnitIn_of_not_mem_nonUnitsIn hfmem3 (fun h => (hd.2 h).2 hfu)
  have h13 : (1 : D.Hp.K) ∈ spanIn R₃ S2 := by
    have := mul_mem_spanIn hfu3.2.2 hf3
    rwa [inv_mul_cancel₀ hfu3.2.1] at this
  have hπ3 : (1 : D.Hp.K) ∈ D.Hp.F.π R₃ := by rw [hS2 R₃ h3A2]; exact h13
  have hpull : (1 : D.Hp.K) ∈ pullback D.Hp.F.X D.Hp.F.π R₃ :=
    mem_spanIn_of_mem ⟨R₃, h3, ⟨le_rfl, subset_rfl⟩, hπ3⟩
  obtain ⟨_, n, hn⟩ := D.q.2.2 R₃ h3 hpull
  rw [one_pow] at hn
  obtain ⟨A3, hA3, hR3A3, hA3W⟩ := hV.pt D.Hp.F.var h3
  obtain ⟨SJ, _, SJA, _, hSJ⟩ := D.q.1 A3 hA3 hA3W
  have hJ : D.JJ R₃ = spanIn R₃ SJ := hSJ R₃ hR3A3
  have h1J : (1 : D.Hp.K) ∈ D.JJ R₃ := by
    rw [hJ] at hn ⊢
    have e : spanIn R₃ (spanIn R₃ SJ) = spanIn R₃ SJ := by unfold spanIn; rw [Submodule.span_eq]
    rwa [e] at hn
  have hJsub : D.JJ R₃ ⊆ (R₃ : Set D.Hp.K) := by
    rw [hJ]; exact spanIn_subset (fun x hx => le_of_mem_spec_of_chartAxioms hB hR3A3 (SJA hx))
  have hjmem : jj ∈ R₃ := hJsub hjj
  have hAle : A ≤ R₀ := le_of_mem_spec_of_chartAxioms hB hsp
  have hinv0 : jj⁻¹ ∈ R₀ := by
    apply hAle; rw [hA]; apply le_normalization; apply Algebra.subset_adjoin
    right; exact ⟨1, h1J, one_div jj⟩
  have hju0 : IsUnitIn R₀ jj := ⟨hd.1 hjmem, hj0, hinv0⟩
  have hju3 : IsUnitIn R₃ jj := isUnitIn_of_not_mem_nonUnitsIn hjmem (fun h => (hd.2 h).2 hju0)
  have hB3 : Algebra.adjoin Λ ((R₃ : Set D.Hp.K) ∪ (fun f => f / jj) '' D.JJ R₃) = R₃ := by
    apply le_antisymm
    · rw [Algebra.adjoin_le_iff]; rintro x (hx | ⟨y, hy, rfl⟩)
      · exact hx
      · show y / jj ∈ R₃
        rw [div_eq_mul_inv]; exact R₃.mul_mem (hJsub hy) hju3.2.2
    · intro x hx; exact Algebra.subset_adjoin (Or.inl hx)
  have hN3 : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalization R₃ = R₃ := by
    obtain ⟨_, hnorm, _⟩ := hB.pt ⟨A3, hA3, hR3A3⟩
    apply le_antisymm
    · rw [Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalization, Algebra.adjoin_le_iff]; intro x hx; exact hnorm x hx
    · exact le_normalization R₃
  rw [hA, hB3, hN3] at hsp
  have hmem : R₀ ∈ D.Hp.F.X := ((hV.gen D.Hp.F.var h3).1 hsp).1
  refine ⟨hmem, ?_⟩
  have h0A2 : R₀ ∈ spec A2 := hV.chart_mem D.Hp.F.var hA2W hmem ((le_of_mem_spec_of_chartAxioms hB hR2A2).trans h20)
  rw [hS2 R₀ h0A2]; exact mem_spanIn_of_le_of_mem hd.1 h13

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.ResidueToTorsorField.divisorPoint_mem_space_and_one_mem_boundaryIdeal (hB : ChartAxioms Λ) (hV : VarietyProperties Λ) {D : DivisorConstructionData Λ p e t} (P : DivisorPointData D) :
    P.η ∈ D.Hp.F.X ∧ (1 : D.Hp.K) ∈ D.Hp.F.π P.η :=
  mem_space_and_one_mem_boundaryIdeal_of_isUnitIn hB hV D P.ηmem P.ξmem P.ξη P.ξoff ⟨P.η.one_mem, one_ne_zero, by simp⟩

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.ResidueToTorsorField
