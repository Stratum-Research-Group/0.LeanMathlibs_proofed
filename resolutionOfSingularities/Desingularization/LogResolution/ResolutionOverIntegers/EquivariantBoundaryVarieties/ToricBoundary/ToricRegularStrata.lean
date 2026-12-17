import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.ToricChart
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ValuativeCriterion
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.NonarchimedeanNorm
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.GaussNormNonarchimedean
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.MonomialLocalizationAtPrime
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ToricRegularStrata
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.GaussNorm
universe u

section
variable {k K' : Type u} [CommRing k] [Field K'] [Algebra k K']

theorem mem_of_forall_mem_spec {T : Subalgebra k K'} {x : K'} (hx : ∀ R ∈ spec T, x ∈ R) : x ∈ T := by
  let I : Ideal T :=
    { carrier := {t | (t : K') * x ∈ T}
      add_mem' := fun {a b} ha hb => by
        show ((a + b : T) : K') * x ∈ T
        rw [Subalgebra.coe_add, add_mul]; exact T.add_mem ha hb
      zero_mem' := by show ((0 : T) : K') * x ∈ T; rw [Subalgebra.coe_zero, zero_mul]; exact T.zero_mem
      smul_mem' := fun c {a} ha => by
        show ((c * a : T) : K') * x ∈ T
        rw [Subalgebra.coe_mul, mul_assoc]; exact T.mul_mem c.2 ha }
  by_cases hI : I = ⊤
  · have h1 : (1 : T) ∈ I := by rw [hI]; exact Submodule.mem_top
    have : ((1 : T) : K') * x ∈ T := h1
    rwa [Subalgebra.coe_one, one_mul] at this
  · obtain ⟨m, hm, hIm⟩ := Ideal.exists_le_maximal I hI
    have hxm := hx _ ⟨m, hm.isPrime, rfl⟩
    obtain ⟨a, b, hb, hab⟩ := (LaurentLocalization.mem_localizationAt_iff hm.isPrime).1 hxm
    have hb0 := LaurentLocalization.coe_ne_zero_of_notMem hb
    have hbI : b ∈ I := by
      show (b : K') * x ∈ T
      rw [hab, mul_div_cancel₀ _ hb0]; exact a.2
    exact absurd (hIm hbI) hb

end

end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ToricRegularStrata
