import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.FunctionFieldModel
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.VarietyValuativeSeparation
namespace Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.VarietyValuativeSeparationSupplement
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
section
universe u

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] {S : Scheme.{u}} [IsIntegral S] (M : _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.FunctionFieldModel S k K)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.VarietyCharts.ValuativeSeparation.exists_valuation_dominates_point (x : S) :
    ∃ O : Subalgebra k K, (∀ z : K, z ∈ O ∨ z⁻¹ ∈ O) ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.Dominates O (M.point x) := by
  obtain ⟨A, hA, hloc⟩ := IsLocalRing.exists_factor_valuationRing (_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.VarietyCharts.ValuativeSeparation.stalkToField M x)
  let O : Subalgebra k K :=
    { A.toSubring with
      algebraMap_mem' := fun c => by
        obtain ⟨a, ha⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.VarietyCharts.ValuativeSeparation.algebraMap_mem_range_stalkToField M x c
        rw [← ha]; exact hA a }
  have hpt : ∀ f ∈ M.point x, ∃ a, _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.VarietyCharts.ValuativeSeparation.stalkToField M x a = f := fun f hf => by
    have hf' : f ∈ Set.range (_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.VarietyCharts.ValuativeSeparation.stalkToField M x) := by rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.VarietyCharts.ValuativeSeparation.coe_point_eq_range_stalkToField M x]; exact hf
    exact hf'
  refine ⟨O, A.mem_or_inv_mem, ?_, ?_⟩
  · intro f hf
    obtain ⟨a, rfl⟩ := hpt f hf
    exact hA a
  · rintro f ⟨hf, hn⟩
    obtain ⟨a, rfl⟩ := hpt _ hf
    refine ⟨hA a, fun hu => hn ?_⟩
    obtain ⟨-, h0, hi⟩ := hu
    have hunit : IsUnit ((_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.VarietyCharts.ValuativeSeparation.stalkToField M x).codRestrict A.toSubring hA a) :=
      ⟨⟨_, ⟨_, hi⟩, Subtype.ext (mul_inv_cancel₀ h0), Subtype.ext (inv_mul_cancel₀ h0)⟩, rfl⟩
    obtain ⟨u, hu⟩ := hloc.map_nonunit a hunit
    have hab : a * ↑u⁻¹ = 1 := by rw [← hu]; exact u.mul_inv
    have e : _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.VarietyCharts.ValuativeSeparation.stalkToField M x ↑u⁻¹ = (_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.VarietyCharts.ValuativeSeparation.stalkToField M x a)⁻¹ := by
      apply eq_inv_of_mul_eq_one_right
      rw [← map_mul, hab, map_one]
    refine ⟨hf, h0, ?_⟩
    rw [← e]
    exact Algebra.subset_adjoin ⟨_, rfl⟩

end

end

end Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.VarietyValuativeSeparationSupplement
