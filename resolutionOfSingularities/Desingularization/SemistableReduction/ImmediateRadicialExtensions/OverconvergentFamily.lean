import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.ImmediateRadicialExtensions.BoundedSubalgebra
open scoped NNReal

namespace Desingularization.SemistableReduction.AlgClosedValuedFields

universe u

open Desingularization.SemistableReduction.AlgClosedValuedFields.OverconvergentSeries

theorem hasOverconvergentFamilyOfHasPolynomialFamily_of_charP {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {p : ℕ} [Fact p.Prime] [CharP k p] :
    HasOverconvergentFamilyOfHasPolynomialFamily k := by
  intro K _ _ v hV hP
  obtain ⟨θ, Λ, hF, hconv, n, τ, hsep, hpol⟩ := hP
  obtain ⟨T, hT, hfrac, hstab⟩ := exists_finite_adjoin_familyCoeff_stable θ hF.const τ hsep hpol hV.1
  have hG := isConvergentTaylorMap_compSelf θ hF hconv
  obtain ⟨ρ, hρ, C, hC⟩ := exists_radius_weightedCoeffsBounded_of_isOverconvergent hT.toFinset (ψ := compSelf θ) (Λ := Λ) id
    (fun g _ => isOverconvergent_compSelf θ hF hconv τ hsep hpol g)
  have hρ0 : 0 < ρ := hF.pos.trans hρ
  have hAB : Algebra.adjoin k T ≤ boundedSubalgebra θ hG ρ hρ0 :=
    Algebra.adjoin_le fun g hg => ⟨C, hC g (hT.mem_toFinset.2 hg)⟩
  refine ⟨θ, Λ, ρ, Algebra.adjoin k T, hF, hρ, ?_, hfrac, hstab, fun g hg => ?_⟩
  · exact (Subalgebra.fg_def).2 ⟨T, hT, rfl⟩
  · obtain ⟨D, hD⟩ := hAB hg
    exact ⟨D, valuation_iterate_familyCoeff_le_of_weightedCoeffsBounded θ hD⟩

end Desingularization.SemistableReduction.AlgClosedValuedFields
