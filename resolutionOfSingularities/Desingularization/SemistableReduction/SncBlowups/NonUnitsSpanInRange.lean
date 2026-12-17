import Desingularization.SemistableReduction.SncBlowups.MonomialPreimageOfResidueMap
open scoped BigOperators
namespace Desingularization.SemistableReduction.SingularLocusIdeals.ExistsStableIdealSncNearClosure
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.Cubes Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses Desingularization.SemistableReduction.SingularLocusIdeals
universe u

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem mem_spanIn_nonUnits_inter_range {R ξ : Subalgebra k K} (hRξ : R ≤ ξ) {r : ℕ} (e : Fin r → Kˣ) (he : ∀ i, (e i : K) ∈ R)
    {x : K} (a : Fin r → ℕ) (hu : Desingularization.LogRegularModels.IsUnitIn R (x / ∏ l, (e l : K) ^ a l)) (hx : x ∈ Desingularization.LogRegularModels.nonUnits ξ) :
    x ∈ Desingularization.LogRegularModels.spanIn ξ (Desingularization.LogRegularModels.nonUnits ξ ∩ Set.range fun i => (e i : K)) := by
  classical
  set P := ∏ l, (e l : K) ^ a l with hP
  have hP0 : P ≠ 0 := Finset.prod_ne_zero_iff.2 fun l _ => pow_ne_zero _ (Units.ne_zero _)
  by_cases hex : ∃ l, 0 < a l ∧ (e l : K) ∈ Desingularization.LogRegularModels.nonUnits ξ
  · obtain ⟨l, hl, hlN⟩ := hex
    set t := x / P * ((e l : K) ^ (a l - 1) * ∏ j ∈ Finset.univ.erase l, (e j : K) ^ a j) with ht
    have htR : t ∈ R := R.mul_mem hu.1 (R.mul_mem (R.pow_mem (he l) _)
      (prod_mem fun j _ => R.pow_mem (he j) _))
    have hxt : x = t * (e l : K) := by
      have h1 : P = (e l : K) ^ (a l - 1) * (e l : K) * ∏ j ∈ Finset.univ.erase l, (e j : K) ^ a j := by
        rw [hP, ← Finset.mul_prod_erase Finset.univ (fun j => (e j : K) ^ a j) (Finset.mem_univ l),
          pow_sub_one_mul (Nat.pos_iff_ne_zero.1 hl)]
      rw [ht, mul_assoc, show ((e l : K) ^ (a l - 1) * ∏ j ∈ Finset.univ.erase l, (e j : K) ^ a j) * (e l : K) = P by
        rw [h1]; ring, div_mul_cancel₀ x hP0]
    rw [hxt]
    have hmem : (e l : K) ∈ Desingularization.LogRegularModels.nonUnits ξ ∩ Set.range fun i => (e i : K) := ⟨hlN, l, rfl⟩
    refine Submodule.span_mono (Set.singleton_subset_iff.2 hmem) ?_
    show t * (e l : K) ∈ Submodule.span ξ {(e l : K)}
    exact Submodule.mem_span_singleton.2 ⟨⟨t, hRξ htR⟩, by rw [Subalgebra.smul_def, smul_eq_mul]⟩
  · exfalso
    simp only [not_exists, not_and] at hex
    have hPU : Desingularization.LogRegularModels.IsUnitIn ξ P := by
      refine isUnitIn_prod _ _ fun l _ => ?_
      by_cases hl : a l = 0
      · rw [hl, pow_zero]; exact isUnitIn_one ξ
      · have hlU : Desingularization.LogRegularModels.IsUnitIn ξ (e l : K) := by
          by_contra hn
          exact hex l (Nat.pos_of_ne_zero hl) ⟨hRξ (he l), hn⟩
        exact isUnitIn_pow hlU _
    have hxP : x = x / P * P := (div_mul_cancel₀ x hP0).symm
    exact hx.2 (by rw [hxP]; exact isUnitIn_mul (isUnitIn_of_le hRξ hu) hPU)

end
end Desingularization.SemistableReduction.SingularLocusIdeals.ExistsStableIdealSncNearClosure
