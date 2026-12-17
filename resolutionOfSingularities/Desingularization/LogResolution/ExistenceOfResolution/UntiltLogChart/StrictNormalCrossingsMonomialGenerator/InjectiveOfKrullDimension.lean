import Desingularization.RegularLocalRing.RegularLocalRingIsDomain
import Mathlib
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.StrictNormalCrossingsMonomialGenerator.InjectiveOfKrullDimension
section

open IsLocalRing

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.StrictNormalCrossingsMonomialGenerator.injective_of_surjective_of_krullDim {D R : Type*} [CommRing D] [CommRing R] [IsLocalRing D] [IsNoetherianRing D] [IsDomain R]
    (φ : D →+* R) (hφ : Function.Surjective φ) (n : ℕ) (hR : ringKrullDim R = n)
    (hgen : (maximalIdeal D).spanFinrank ≤ n) : Function.Injective φ := by
  have hle : ringKrullDim R ≤ ringKrullDim D := ringKrullDim_le_of_surjective φ hφ
  have hDle : ringKrullDim D ≤ ((maximalIdeal D).spanFinrank : WithBot ℕ∞) :=
    ringKrullDim_le_spanFinrank_maximalIdeal D
  have hgen' : (((maximalIdeal D).spanFinrank : ℕ) : WithBot ℕ∞) ≤ (n : WithBot ℕ∞) := by
    exact_mod_cast hgen
  have hDn : ringKrullDim D = n :=
    le_antisymm (hDle.trans hgen') (hR ▸ hle)
  have hreg : IsRegularLocalRing D :=
    IsRegularLocalRing.of_spanFinrank_maximalIdeal_le D (by rw [hDn]; exact hgen')
  have : IsDomain D := _root_.Desingularization.RegularLocalRings.Normality.IsRegularLocalRing.isDomain D
  rw [injective_iff_map_eq_zero]
  intro a ha
  by_contra h0
  have hnzd : a ∈ nonZeroDivisors D := mem_nonZeroDivisors_of_ne_zero h0
  have h1 := ringKrullDim_succ_le_of_surjective φ hφ hnzd ha
  rw [hR, hDn] at h1
  have h2 : ((n + 1 : ℕ) : WithBot ℕ∞) ≤ (n : WithBot ℕ∞) := by exact_mod_cast h1
  have h3 : n + 1 ≤ n := by exact_mod_cast h2
  omega

end

end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.StrictNormalCrossingsMonomialGenerator.InjectiveOfKrullDimension
