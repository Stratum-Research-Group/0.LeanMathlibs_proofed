import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.NormalizedBlowupMembership
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.NormalizationDomination
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra
universe u

section
variable {k K K' : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem normalization_adjoin_comap_unit_le (hb : SpecLocalizationProperties vk) (i : K →ₐ[k] K') {R1 : Subalgebra vk.integer K} {rR1 : Set K} {h : K}
    {R R' Q : Subalgebra vk.integer K'} {P : Set K'} {j u : K'}
    (hRq : R'.comap (i.restrictScalars vk.integer) ∈ spec (GlobalPrincipalization.normalization (Algebra.adjoin vk.integer ((R1 : Set K) ∪ (fun f => f / h) '' rR1))))
    (hR1R : R1.map (i.restrictScalars vk.integer) ≤ R) (hRQ : R ≤ Q) (hQ : IsNormal Q) (hdom : Dominates R' Q) (hj0 : j ≠ 0)
    (hP : ∀ x ∈ P, x / j ∈ Q) (hr : ∀ f ∈ rR1, i (f / h) * j ∈ P) (hu : u * j ∈ P) (huU : IsUnitIn R' u) :
    GlobalPrincipalization.normalization (Algebra.adjoin vk.integer (i '' (R'.comap (i.restrictScalars vk.integer) : Set K) ∪ {u, u⁻¹})) ≤ Q := by
  have hPQ : ∀ y, y * j ∈ P → y ∈ Q := fun y hy => by
    have hy' := hP _ hy
    rwa [mul_div_assoc, div_self hj0, mul_one] at hy'
  have huQ : u ∈ Q := hPQ u hu
  have hDQ : (GlobalPrincipalization.normalization (Algebra.adjoin vk.integer ((R1 : Set K) ∪ (fun f => f / h) '' rR1))).map (i.restrictScalars vk.integer) ≤ Q := by
    refine map_normalization_le hb i ?_ hQ
    rw [AlgHom.map_adjoin]
    refine Algebra.adjoin_le ?_
    rintro _ ⟨x, hx | ⟨f, hf, rfl⟩, rfl⟩
    · exact hRQ (hR1R (Subalgebra.mem_map.2 ⟨x, hx, rfl⟩))
    · exact hPQ _ (hr f hf)
  refine normalization_le hb (Algebra.adjoin_le ?_) hQ
  rintro x (⟨y, hy, rfl⟩ | rfl | rfl)
  · obtain ⟨a, ha, b, hbD, hbu, rfl⟩ := ((hb.spec_iff).1 hRq).2.2 y hy
    have haQ : i a ∈ Q := hDQ (Subalgebra.mem_map.2 ⟨a, ha, rfl⟩)
    have hbQ : i b ∈ Q := hDQ (Subalgebra.mem_map.2 ⟨b, hbD, rfl⟩)
    have hbU : IsUnitIn Q (i b) := isUnitIn_of_dominates_of_mem hdom hbQ ((isUnitIn_comap_iff i R' b).1 hbu)
    rw [map_div₀, div_eq_mul_inv]
    exact Q.mul_mem haQ hbU.2.2
  · exact huQ
  · exact (isUnitIn_of_dominates_of_mem hdom huQ huU).2.2

end
end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.NormalizationDomination
