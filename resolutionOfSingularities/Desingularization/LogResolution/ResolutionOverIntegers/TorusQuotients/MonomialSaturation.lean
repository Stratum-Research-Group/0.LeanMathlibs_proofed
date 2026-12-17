import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.SaturatedMonomialChart
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.ChartSectionHom
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SaturatedMonomialChart
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.ToricChartSupNorm Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.AwayToricChart
universe u

section
variable {k K K' : Type u} [CommRing k] [Field K] [Algebra k K] [Field K'] [Algebra k K'] [Algebra K K']
  [IsScalarTower k K K']

theorem isIntegral_of_le {A B : Subalgebra k K'} (h : A ≤ B) {x : K'} (hx : IsIntegral A x) : IsIntegral B x := by
  obtain ⟨P, hm, he⟩ := hx
  refine ⟨P.map (Subalgebra.inclusion h).toRingHom, hm.map _, ?_⟩
  rw [Polynomial.eval₂_map]
  have e : (algebraMap B K').comp (Subalgebra.inclusion h).toRingHom = algebraMap A K' :=
    RingHom.ext fun _ => rfl
  rw [e]
  exact he

theorem laurentMonomial_add {l : ℕ} {v : Fin l → K'} (hv0 : ∀ j, v j ≠ 0) (b b' : Fin l → ℤ) :
    laurentMonomial v (b + b') = laurentMonomial v b * laurentMonomial v b' := by
  unfold laurentMonomial
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun j _ => by rw [Pi.add_apply, zpow_add₀ (hv0 j)]

theorem laurentMonomial_zero {l : ℕ} (v : Fin l → K') : laurentMonomial v 0 = 1 := by
  unfold laurentMonomial
  simp

end

end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SaturatedMonomialChart
