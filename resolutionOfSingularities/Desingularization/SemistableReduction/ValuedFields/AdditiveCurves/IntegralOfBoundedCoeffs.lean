import Desingularization.SemistableReduction.ValuedFields.SemistableModel.InfinitePerfectField
import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.BoundedSubspace
open scoped NNReal

namespace Desingularization.SemistableReduction.RegularModels.AdditiveCurves

universe u

open Desingularization.SemistableReduction.RegularModels.AdditiveCurves.OverconvergentPolynomials

theorem isIntegral_of_bounded_coeffs {k : Type u} [Field k] [Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k] {p : ℕ} [Fact p.Prime] [CharP k p] :
    PolynomialOver k := by
  intro K _ _ v hV hP
  obtain ⟨θ, Λ, hF, hconv, n, τ, hsep, hpol⟩ := hP
  obtain ⟨T, hT, hfrac, hstab⟩ := exists_stable θ hF.const τ hsep hpol hV.1
  have hG := phi_satisfies θ hF hconv
  obtain ⟨ρ, hρ, C, hC⟩ := isIntegral_finset_sum hT.toFinset (ψ := evaluationMap θ) (Λ := Λ) id
    (fun g _ => extension_evaluationMap θ hF hconv τ hsep hpol g)
  have hρ0 : 0 < ρ := hF.pos.trans hρ
  have hAB : Algebra.adjoin k T ≤ boundedSubspace θ hG ρ hρ0 :=
    Algebra.adjoin_le fun g hg => ⟨C, hC g (hT.mem_toFinset.2 hg)⟩
  refine ⟨θ, Λ, ρ, Algebra.adjoin k T, hF, hρ, ?_, hfrac, hstab, fun g hg => ?_⟩
  · exact (Subalgebra.fg_def).2 ⟨T, hT, rfl⟩
  · obtain ⟨D, hD⟩ := hAB hg
    exact ⟨D, exists_bound_of_bounded θ hD⟩

end Desingularization.SemistableReduction.RegularModels.AdditiveCurves
