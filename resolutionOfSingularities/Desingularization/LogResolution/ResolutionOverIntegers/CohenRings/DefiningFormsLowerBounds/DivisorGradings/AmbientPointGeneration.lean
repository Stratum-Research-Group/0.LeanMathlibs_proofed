import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.DivisorPointDomination
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.ImageInResidueFieldPreimage
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.DivisorPointCoordinates
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.DivisorConstruction
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.GaussExtension
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.DefiningForms
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.ResidueTorsorCoordinates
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

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.ResidueToTorsorField.exists_ambientPoint_generates_of_one_mem_boundaryIdeal (hB : ChartAxioms Λ) (hV : VarietyProperties Λ) (hT : RadiusTorsorLocallyLaurentOffBoundary Λ) {D : DivisorConstructionData Λ p e t} (P : DivisorPointData D)
    {R₀ : Subalgebra Λ D.Hp.K} (h0 : R₀ ∈ D.Hp.F.X) (hoff : (1 : D.Hp.K) ∈ D.Hp.F.π R₀) (hle : R₀ ≤ P.η) :
    ∃ RY ∈ D.S.FY.X, ∃ _ : RY ≤ P.ηY,
      (∀ x : D.ym.η, (x : D.S.KY) ∈ RY → algebraMap D.H.K D.Hp.K (D.ym.ρ x) ∈ R₀) ∧
      (∀ i, D.torusCoordinates i ∈ R₀ ∧ (D.torusCoordinates i)⁻¹ ∈ R₀) ∧
      ∀ Lsub : Subalgebra Λ P.K', (∀ x : P.ηY, (x : D.S.KY) ∈ RY → P.ρY x ∈ Lsub) →
        (∀ i, P.torusCoordinate i ∈ Lsub ∧ (P.torusCoordinate i)⁻¹ ∈ Lsub) →
        (∀ a ∈ Lsub, ∀ b ∈ Lsub, IsUnitIn (imageInResidueField P.η P.ρ R₀) b → a * b⁻¹ ∈ Lsub) →
        ∀ z : P.η, (z : D.Hp.K) ∈ R₀ → P.ρ z ∈ Lsub := by
  have hr : 0 < D.S.radiusExponent := Nat.succ_pos _
  obtain ⟨hRH, hoffH, hloc⟩ := hT D.H.K D.Hp.K D.j D.H.F D.S.radiusExponent D.Tp D.Hp.F hr D.isRadiusTorsorFrame D.thyp R₀ h0 hoff
  obtain ⟨RY, hRYm, hRYle, himm⟩ := D.ym.imm _ hRH hoffH
  have hx : ∀ x : D.ym.η, (x : D.S.KY) ∈ RY → algebraMap D.H.K D.Hp.K (D.ym.ρ x) ∈ R₀ :=
    fun x hx => himm.1 (Algebra.subset_adjoin (Or.inl (Or.inl ⟨x, hx, rfl⟩)))
  have hRY : RY ≤ P.ηY := le_basePoint_of_map_mem_divisorPoint hB hV P hRYm hRYle (fun x hx' => hle (hx x hx'))
  have hTi : ∀ i, D.torusCoordinates i ∈ R₀ ∧ (D.torusCoordinates i)⁻¹ ∈ R₀ := by
    intro i
    refine Fin.lastCases ?_ (fun i => ?_) i
    · rw [torsorCoordinates_last]
      exact ⟨hloc.1 (Algebra.subset_adjoin (Or.inr (Or.inl rfl))),
        hloc.1 (Algebra.subset_adjoin (Or.inr (Or.inr rfl)))⟩
    · rw [torsorCoordinates_castSucc, ← map_inv₀]
      exact ⟨himm.1 (Algebra.subset_adjoin (Or.inl (Or.inr ⟨i, rfl⟩))),
        himm.1 (Algebra.subset_adjoin (Or.inr ⟨i, rfl⟩))⟩
  refine ⟨RY, hRYm, hRY, hx, hTi, fun Lsub g1 g2 g3 => ?_⟩
  have s1 : Algebra.adjoin Λ ({z | ∃ x : D.ym.η, (x : D.S.KY) ∈ RY ∧ z = D.ym.ρ x} ∪ Set.range D.ym.T ∪
      Set.range (fun i => (D.ym.T i)⁻¹)) ≤ comapBase (K := D.H.K) (preimage P.η P.ρ Lsub) := by
    rw [Algebra.adjoin_le_iff]
    rintro c ((⟨x, hxRY, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩)
    · obtain ⟨h, hρ⟩ := P.ρYeq ⟨x, hRY hxRY⟩
      show algebraMap D.H.K D.Hp.K (D.ym.ρ x) ∈ preimage P.η P.ρ Lsub
      exact mem_preimage ⟨_, h⟩ (by rw [← hρ]; exact g1 _ hxRY)
    · show algebraMap D.H.K D.Hp.K (D.ym.T i) ∈ preimage P.η P.ρ Lsub
      rw [← torsorCoordinates_castSucc]; exact (torsorCoordinates_mem_preimage P g2 _).1
    · show algebraMap D.H.K D.Hp.K (D.ym.T i)⁻¹ ∈ preimage P.η P.ρ Lsub
      rw [map_inv₀, ← torsorCoordinates_castSucc]; exact (torsorCoordinates_mem_preimage P g2 _).2
  have s2 : ∀ h ∈ comapBase (K := D.H.K) R₀, algebraMap D.H.K D.Hp.K h ∈ preimage P.η P.ρ Lsub := by
    intro h hh
    obtain ⟨a, ha, b, hb, hbu, rfl⟩ := himm.2 h hh
    have hbu' : IsUnitIn R₀ (algebraMap D.H.K D.Hp.K b) :=
      ⟨hbu.1, (map_ne_zero _).2 hbu.2.1, by rw [← map_inv₀]; exact hbu.2.2⟩
    have hz : algebraMap D.H.K D.Hp.K (a / b) ∈ P.η := hle hh
    exact mem_preimage ⟨_, hz⟩ (residue_mem_of_mul_eq P hle g3 hz (s1 ha) (s1 hb) hbu'
      (by
        show algebraMap D.H.K D.Hp.K (a / b) * algebraMap D.H.K D.Hp.K b = algebraMap D.H.K D.Hp.K a
        rw [map_div₀, div_mul_cancel₀ _ hbu'.2.1]))
  have s3 : Algebra.adjoin Λ (((mapToExtensionField (K' := D.Hp.K) (comapBase (K := D.H.K) R₀) : Subalgebra Λ D.Hp.K) : Set D.Hp.K) ∪
      {D.Tp, D.Tp⁻¹}) ≤ preimage P.η P.ρ Lsub := by
    rw [Algebra.adjoin_le_iff]
    rintro c (⟨h, hh, rfl⟩ | rfl | rfl)
    · exact s2 h hh
    · rw [← torsorCoordinates_last]; exact (torsorCoordinates_mem_preimage P g2 _).1
    · rw [← torsorCoordinates_last]; exact (torsorCoordinates_mem_preimage P g2 _).2
  intro z hz
  obtain ⟨a, ha, b, hb, hbu, hzab⟩ := hloc.2 z hz
  exact residue_mem_of_mul_eq P hle g3 z.2 (s3 ha) (s3 hb) hbu (by rw [hzab, div_mul_cancel₀ _ hbu.2.1])

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.ResidueToTorsorField
