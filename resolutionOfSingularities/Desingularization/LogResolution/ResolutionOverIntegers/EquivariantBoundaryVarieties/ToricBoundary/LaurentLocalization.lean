import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.MonomialFractions
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart
universe u

section
variable {k : Type u} [CommRing k] {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra K K'] [Algebra k K']
  [IsScalarTower k K K'] {A : Subalgebra k K} {r l : ℕ} {Q : AddSubmonoid (Fin r → ℤ)} {e : Fin r → Kˣ}
  {α : Fin r → ℤ} (t : Fin l → K'ˣ) {Q' : AddSubmonoid (Fin (r + l) → ℤ)}

def laurentLocalization (A : Subalgebra k K) (g : K) (t : Fin l → K'ˣ) : Subalgebra k K' :=
  Algebra.adjoin k ((mapToExtensionField (K' := K') A : Set K') ∪ {(algebraMap K K' g)⁻¹} ∪
      Set.range (fun i => (t i : K')) ∪ Set.range (fun i => ((t i)⁻¹ : K'ˣ) : Fin l → K'))

theorem unitMonomial_mem_laurentLocalization (g : K) (d : Fin l → ℤ) : unitMonomial t d ∈ laurentLocalization A g t := by
  unfold unitMonomial
  rw [Units.coe_prod]
  refine Subalgebra.prod_mem _ (fun j _ => ?_)
  rcases Int.eq_nat_or_neg (d j) with ⟨n, hn | hn⟩
  · rw [hn, zpow_natCast, Units.val_pow_eq_pow_val]
    have hj : (t j : K') ∈ laurentLocalization A g t := Algebra.subset_adjoin (Or.inl (Or.inr ⟨j, rfl⟩))
    exact Subalgebra.pow_mem _ hj n
  · rw [hn, zpow_neg, zpow_natCast, ← inv_pow, Units.val_pow_eq_pow_val]
    have hj : (((t j)⁻¹ : K'ˣ) : K') ∈ laurentLocalization A g t := Algebra.subset_adjoin (Or.inr ⟨j, rfl⟩)
    exact Subalgebra.pow_mem _ hj n

theorem exists_shift_mem_adjoinMonomials_of_mem_laurentLocalization (hQ'T : IsToric Q') (hα' : IsInterior Q' (Fin.append α 0)) {x : K'}
    (hx : x ∈ laurentLocalization A (unitMonomial e α) t) : ∃ N : ℕ, unitMonomial (appendUnits e t) (N • Fin.append α 0) * x ∈ adjoinMonomials A Q' (appendUnits e t) := by
  set B := adjoinMonomials A Q' (appendUnits e t)
  set E := unitMonomial (appendUnits e t) (Fin.append α 0)
  have hE : ∀ N : ℕ, unitMonomial (appendUnits e t) (N • Fin.append α 0) = E ^ N := fun N => unitMonomial_nsmul _ _ _
  let P : Subalgebra k K' :=
    { carrier := {y | ∃ N : ℕ, E ^ N * y ∈ B}
      mul_mem' := by
        rintro y z ⟨N, hN⟩ ⟨M, hM⟩
        refine ⟨N + M, ?_⟩
        have : E ^ (N + M) * (y * z) = (E ^ N * y) * (E ^ M * z) := by ring
        rw [this]; exact B.mul_mem hN hM
      add_mem' := by
        rintro y z ⟨N, hN⟩ ⟨M, hM⟩
        have hEB : E ∈ B := unitMonomial_mem_adjoinMonomials A e t hα'.1
        refine ⟨N + M, ?_⟩
        have : E ^ (N + M) * (y + z) = E ^ M * (E ^ N * y) + E ^ N * (E ^ M * z) := by ring
        rw [this]
        exact B.add_mem (B.mul_mem (B.pow_mem hEB M) hN) (B.mul_mem (B.pow_mem hEB N) hM)
      algebraMap_mem' := fun c => ⟨0, by rw [pow_zero, one_mul]; exact B.algebraMap_mem c⟩ }
  have hle : laurentLocalization A (unitMonomial e α) t ≤ P := by
    apply Algebra.adjoin_le
    rintro y (((ha | rfl) | ⟨i, rfl⟩) | ⟨i, rfl⟩)
    · exact ⟨0, by rw [pow_zero, one_mul]; exact Algebra.subset_adjoin (Or.inl ha)⟩
    · refine ⟨1, ?_⟩
      have hE1 : E = algebraMap K K' (unitMonomial e α) := unitMonomial_appendUnits_append_zero e t α
      rw [pow_one, hE1, mul_inv_cancel₀]
      · exact B.one_mem
      · rw [map_ne_zero]; exact unitMonomial_ne_zero _ _
    · obtain ⟨N, hN⟩ := exists_unitMonomial_mul_mem_adjoinMonomials A e t hQ'T hα' (Fin.append 0 (Pi.single i 1))
      refine ⟨N, ?_⟩
      show E ^ N * (t i : K') ∈ B
      rw [← hE, coe_eq_unitMonomial_appendUnits e t i]; exact hN
    · obtain ⟨N, hN⟩ := exists_unitMonomial_mul_mem_adjoinMonomials A e t hQ'T hα' (-Fin.append 0 (Pi.single i 1))
      refine ⟨N, ?_⟩
      show E ^ N * (((t i)⁻¹ : K'ˣ) : K') ∈ B
      rw [← hE, coe_inv_eq_unitMonomial_appendUnits e t i]; exact hN
  obtain ⟨N, hN⟩ := hle hx
  exact ⟨N, by rw [hE]; exact hN⟩

end

end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization
