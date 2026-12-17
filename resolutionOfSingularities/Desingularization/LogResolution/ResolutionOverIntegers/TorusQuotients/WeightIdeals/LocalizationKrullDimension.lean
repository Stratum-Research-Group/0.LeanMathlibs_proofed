import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.WeightIdeals.ChartMonomials
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.HomogeneousCoordinates
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
universe u
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K]

theorem mem_nonUnitsIn_localizationAt_iff {A : Subalgebra k K} {p : Ideal A} (hp : p.IsPrime) {x : K} :
    x ∈ nonUnitsIn (localizationAt A p) ↔ x ∈ spanIn (localizationAt A p) ((fun a : A => (a : K)) '' (p : Set A)) := by
  constructor
  · intro hx
    obtain ⟨a, b, hb, rfl⟩ := (mem_localizationAt hp).1 hx.1
    have ha : a ∈ p := by
      by_contra ha
      exact hx.2 (NormalAffineChart.isUnitIn_localizationAt_div hp ha hb)
    rw [div_eq_inv_mul]
    exact Submodule.smul_mem _ (⟨(b : K)⁻¹, (isUnitIn_localizationAt hb).2.2⟩ : localizationAt A p)
      (Submodule.subset_span ⟨a, ha, rfl⟩)
  · intro hx
    rw [← NormalAffineChart.spanIn_nonUnitsIn_eq (NormalAffineChart.isLocalSubalgebra_localizationAt hp)]
    refine Submodule.span_mono ?_ hx
    rintro _ ⟨a, ha, rfl⟩
    exact ⟨le_localizationAt A p a.2, (NormalAffineChart.mem_iff_not_isUnitIn_localizationAt hp a).1 ha⟩

theorem ringKrullDim_localizationAt_add_one_le {A : Subalgebra k K} {p q : Ideal A} (hp : p.IsPrime) (hq : q.IsPrime) (hpq : p < q) :
    ringKrullDim (localizationAt A p) + 1 ≤ ringKrullDim (localizationAt A q) := by
  have h1 := le_localizationAt A p
  have h2 := le_localizationAt A q
  letI : Algebra A (localizationAt A p) := (Subalgebra.inclusion h1).toRingHom.toAlgebra
  haveI := NormalAffineChart.isLocalization_atPrime_localizationAt hp h1
  letI : Algebra A (localizationAt A q) := (Subalgebra.inclusion h2).toRingHom.toAlgebra
  haveI := NormalAffineChart.isLocalization_atPrime_localizationAt hq h2
  rw [IsLocalization.AtPrime.ringKrullDim_eq_height p (localizationAt A p),
    IsLocalization.AtPrime.ringKrullDim_eq_height q (localizationAt A q)]
  have key := Ideal.height_add_one_le_of_lt_of_isPrime hpq
  exact_mod_cast key

end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.HomogeneousCoordinates
