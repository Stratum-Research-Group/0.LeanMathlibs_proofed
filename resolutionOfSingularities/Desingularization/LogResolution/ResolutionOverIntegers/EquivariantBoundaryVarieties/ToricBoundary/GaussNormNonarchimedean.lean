import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.GaussNorm
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.GaussNorm
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion
universe u

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]
  {R : Subalgebra k K} {r : ℕ} {Q : AddSubmonoid (Fin r → ℤ)} {e : Fin r → Kˣ}

theorem gaussNorm_nonneg (hR : HasMonomialExpansions R Q e) (W : (Fin r → ℤ) → ℝ) (f : K) : 0 ≤ gaussNorm hR W f := by
  unfold gaussNorm; split_ifs
  · exact maxWeight_nonneg _ _
  · exact le_rfl

theorem gaussNorm_mul (hR : HasMonomialExpansions R Q e) {W : (Fin r → ℤ) → ℝ} (hW : IsMonomialWeight R Q e W) {f g : K} (hf : f ∈ R) (hg : g ∈ R) :
    gaussNorm hR W (f * g) = gaussNorm hR W f * gaussNorm hR W g := by
  by_cases hf0 : f = 0
  · rw [hf0, zero_mul, gaussNorm_zero, zero_mul]
  by_cases hg0 : g = 0
  · rw [hg0, mul_zero, gaussNorm_zero, mul_zero]
  obtain ⟨s, h, hE, hfe, hN⟩ := exists_isReducedMonomialExpansion_gaussNorm_eq_maxWeight hR W hf hf0
  obtain ⟨s', h', hE', hge, hN'⟩ := exists_isReducedMonomialExpansion_gaussNorm_eq_maxWeight hR W hg hg0
  have hfg := R.mul_mem hf hg
  have hfg0 := mul_ne_zero hf0 hg0
  obtain ⟨s'', h'', hE'', hfge, hN''⟩ := exists_isReducedMonomialExpansion_gaussNorm_eq_maxWeight hR W hfg hfg0
  apply le_antisymm
  · refine gaussNorm_le_of_mem_monomialSpanOfSet hR hW hfg hfg0 (mul_nonneg (gaussNorm_nonneg hR W f) (gaussNorm_nonneg hR W g)) ?_
    have key : (∑ q ∈ s, unitMonomial e q * h q) * (∑ q ∈ s', unitMonomial e q * h' q) ∈
        monomialSpanOfSet R e (weightLeSet Q W (gaussNorm hR W f * gaussNorm hR W g)) := by
      rw [Finset.sum_mul_sum]
      unfold monomialSpanOfSet spanIn
      refine Submodule.sum_mem _ (fun q hq => Submodule.sum_mem _ (fun q' hq' => ?_))
      have e1 : unitMonomial e q * h q * (unitMonomial e q' * h' q') = unitMonomial e (q + q') * (h q * h' q') := by
        rw [unitMonomial_add]; ring
      rw [e1]
      refine unitMonomial_mul_mem_monomialSpanOfSet (Q.add_mem (hE.1 hq) (hE'.1 hq')) ?_ (R.mul_mem (hE.2.2 q hq).1 (hE'.2.2 q' hq').1)
      rw [hW.mul _ (hE.1 hq) _ (hE'.1 hq'), hN, hN']
      exact mul_le_mul (le_maxWeight hq) (le_maxWeight hq') (hW.pos _ (hE'.1 hq')).le (maxWeight_nonneg _ _)
    rw [← hfe, ← hge] at key
    exact key
  · have hfs : (∑ q ∈ s, unitMonomial e q * h q) ≠ 0 := by rw [← hfe]; exact hf0
    have hgs : (∑ q ∈ s', unitMonomial e q * h' q) ≠ 0 := by rw [← hge]; exact hg0
    obtain ⟨x0, hx0, hxe, hxm⟩ := exists_maxWeight_eq (nonempty_of_sum_ne_zero hfs) (fun q hq => (hW.pos q (hE.1 hq)).le)
    obtain ⟨y0, hy0, hye, hym⟩ := exists_maxWeight_eq (nonempty_of_sum_ne_zero hgs) (fun q hq => (hW.pos q (hE'.1 hq)).le)
    have hprod : (∑ q ∈ s, unitMonomial e q * h q) * (∑ q ∈ s', unitMonomial e q * h' q) = ∑ q ∈ s'', unitMonomial e q * h'' q := by
      rw [← hfe, ← hge, ← hfge]
    obtain ⟨q, hq, hqW⟩ := hR.gauss W hW.pos hW.le1 hW.unit hW.mul s s' s'' h h' h'' hE hE' hE'' hprod x0 hx0 hxm
      y0 hy0 hym
    rw [hN, hN', hN'', hxe, hye]
    exact hqW.trans (le_maxWeight hq)

theorem gaussNorm_add_le_max (hR : HasMonomialExpansions R Q e) {W : (Fin r → ℤ) → ℝ} (hW : IsMonomialWeight R Q e W) {f g : K} (hf : f ∈ R) (hg : g ∈ R) :
    gaussNorm hR W (f + g) ≤ max (gaussNorm hR W f) (gaussNorm hR W g) := by
  by_cases hs : f + g = 0
  · rw [hs, gaussNorm_zero]; exact le_max_of_le_left (gaussNorm_nonneg hR W f)
  by_cases hf0 : f = 0
  · rw [hf0, zero_add]; exact le_max_right _ _
  by_cases hg0 : g = 0
  · rw [hg0, add_zero]; exact le_max_left _ _
  obtain ⟨s, h, hE, hfe, hN⟩ := exists_isReducedMonomialExpansion_gaussNorm_eq_maxWeight hR W hf hf0
  obtain ⟨s', h', hE', hge, hN'⟩ := exists_isReducedMonomialExpansion_gaussNorm_eq_maxWeight hR W hg hg0
  have k1 := sum_mem_monomialSpanOfSet_weightLeSet hE (t := max (gaussNorm hR W f) (gaussNorm hR W g))
    (fun q hq => (le_maxWeight hq).trans (by rw [← hN]; exact le_max_left _ _))
  have k2 := sum_mem_monomialSpanOfSet_weightLeSet hE' (t := max (gaussNorm hR W f) (gaussNorm hR W g))
    (fun q hq => (le_maxWeight hq).trans (by rw [← hN']; exact le_max_right _ _))
  rw [← hfe] at k1
  rw [← hge] at k2
  refine gaussNorm_le_of_mem_monomialSpanOfSet hR hW (R.add_mem hf hg) hs (le_max_of_le_left (gaussNorm_nonneg hR W f)) ?_
  unfold monomialSpanOfSet spanIn at k1 k2 ⊢
  exact Submodule.add_mem _ k1 k2

theorem isNonarchimedeanNormOn_gaussNorm (hR : HasMonomialExpansions R Q e) {W : (Fin r → ℤ) → ℝ} (hW : IsMonomialWeight R Q e W) : IsNonarchimedeanNormOn R (gaussNorm hR W) where
  zero := gaussNorm_zero hR W
  one := by
    have := gaussNorm_unitMonomial hR hW Q.zero_mem
    rwa [unitMonomial_zero, hW.unit 0 Q.zero_mem (by rw [unitMonomial_zero]; exact isUnitIn_one R)] at this
  nonneg := gaussNorm_nonneg hR W
  le_one := fun f hf => by
    by_cases hf0 : f = 0
    · rw [hf0, gaussNorm_zero]; exact zero_le_one
    obtain ⟨s, h, hE, -, hN⟩ := exists_isReducedMonomialExpansion_gaussNorm_eq_maxWeight hR W hf hf0
    rw [hN]; exact maxWeight_le zero_le_one (fun q hq => hW.le1 q (hE.1 hq))
  pos := fun f hf hf0 => by
    obtain ⟨s, h, hE, hfe, hN⟩ := exists_isReducedMonomialExpansion_gaussNorm_eq_maxWeight hR W hf hf0
    have hfs : (∑ q ∈ s, unitMonomial e q * h q) ≠ 0 := by rw [← hfe]; exact hf0
    obtain ⟨q, hq⟩ := nonempty_of_sum_ne_zero hfs
    rw [hN]; exact lt_of_lt_of_le (hW.pos q (hE.1 hq)) (le_maxWeight hq)
  mul := fun f hf g hg => gaussNorm_mul hR hW hf hg
  add := fun f hf g hg => gaussNorm_add_le_max hR hW hf hg
end
end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.GaussNorm
