import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TransverseCuts.ChartRegularityProperties
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.LogCharts
open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.JacobianIffCutOut
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras
universe u
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem ker_eq_maximalIdeal (hB : SubalgebraSpecProperties k) {ξ : Subalgebra k K} [IsLocalRing ξ] {ρ : ξ →ₐ[k] K'} (h : IsResidueMap ξ ρ) :
    RingHom.ker ρ = IsLocalRing.maximalIdeal ξ := by
  ext x
  rw [RingHom.mem_ker, h.2, hB.isU_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]

noncomputable def residueFieldEquiv (hB : SubalgebraSpecProperties k) {ξ : Subalgebra k K} [IsLocalRing ξ] {ρ : ξ →ₐ[k] K'}
    (h : IsResidueMap ξ ρ) : IsLocalRing.ResidueField ξ ≃ₐ[k] K' :=
  (Ideal.quotientEquivAlgOfEq k (ker_eq_maximalIdeal hB h).symm).trans (Ideal.quotientKerAlgEquivOfSurjective h.1)

theorem exists_isResidueMap (hB : SubalgebraSpecProperties k) {ξ : Subalgebra k K} [IsLocalRing ξ] :
    ∃ (K₂ : Type u) (_ : Field K₂) (_ : Algebra k K₂) (ρ : ξ →ₐ[k] K₂), IsResidueMap ξ ρ := by
  refine ⟨IsLocalRing.ResidueField ξ, inferInstance, inferInstance,
    IsScalarTower.toAlgHom k ξ (IsLocalRing.ResidueField ξ), ?_, fun f => ?_⟩
  · intro x
    obtain ⟨y, hy⟩ := IsLocalRing.residue_surjective x
    exact ⟨y, by rw [IsScalarTower.toAlgHom_apply, IsLocalRing.ResidueField.algebraMap_eq, hy]⟩
  · rw [IsScalarTower.toAlgHom_apply, IsLocalRing.ResidueField.algebraMap_eq, IsLocalRing.residue_eq_zero_iff,
      IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, hB.isU_iff]

end Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.JacobianIffCutOut
