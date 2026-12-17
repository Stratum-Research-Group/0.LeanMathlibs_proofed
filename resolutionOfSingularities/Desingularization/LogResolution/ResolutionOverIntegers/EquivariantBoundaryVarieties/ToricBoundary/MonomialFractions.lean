import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.MonomialLocalizationAtPrime
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart
universe u

section
variable {k : Type u} [CommRing k] {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra K K'] [Algebra k K']
  [IsScalarTower k K K'] {r l : ℕ} (A : Subalgebra k K) (e : Fin r → Kˣ) (t : Fin l → K'ˣ)
  {Q' : AddSubmonoid (Fin (r + l) → ℤ)} {α : Fin r → ℤ}

theorem unitMonomial_mem_adjoinMonomials {q : Fin (r + l) → ℤ} (hq : q ∈ Q') : unitMonomial (appendUnits e t) q ∈ adjoinMonomials A Q' (appendUnits e t) :=
  Algebra.subset_adjoin (Or.inr ⟨q, hq, rfl⟩)

theorem exists_unitMonomial_mul_mem_adjoinMonomials (hQ'T : IsToric Q') (hα' : IsInterior Q' (Fin.append α 0)) (w : Fin (r + l) → ℤ) :
    ∃ N : ℕ, unitMonomial (appendUnits e t) (N • Fin.append α 0) * unitMonomial (appendUnits e t) w ∈ adjoinMonomials A Q' (appendUnits e t) := by
  obtain ⟨N, hN⟩ := exists_add_nsmul_mem_of_isInterior hQ'T hα' w
  refine ⟨N, ?_⟩
  rw [← unitMonomial_add, add_comm (N • Fin.append α 0) w]
  exact unitMonomial_mem_adjoinMonomials A e t hN

theorem unitMonomial_appendUnits_append_zero (a : Fin r → ℤ) : unitMonomial (appendUnits e t) (Fin.append a 0) = algebraMap K K' (unitMonomial e a) := by
  rw [appendUnits, unitMonomial_append, unitMonomial_zero, mul_one]

theorem unitMonomial_single (i : Fin l) : unitMonomial t (Pi.single i 1) = (t i : K') := by
  unfold unitMonomial
  rw [Units.coe_prod]
  rw [Finset.prod_eq_single i]
  · simp
  · intro j _ hj
    simp [Pi.single_apply, hj]
  · intro h
    exact absurd (Finset.mem_univ i) h

theorem coe_eq_unitMonomial_appendUnits (i : Fin l) : (t i : K') = unitMonomial (appendUnits e t) (Fin.append 0 (Pi.single i 1)) := by
  rw [appendUnits, unitMonomial_append, unitMonomial_zero, map_one, one_mul, unitMonomial_single]

theorem coe_inv_eq_unitMonomial_appendUnits (i : Fin l) : (((t i)⁻¹ : K'ˣ) : K') = unitMonomial (appendUnits e t) (-Fin.append 0 (Pi.single i 1)) := by
  rw [unitMonomial_neg, ← coe_eq_unitMonomial_appendUnits]
  simp

theorem exists_eq_div_adjoinMonomials (hA : ∀ x : K, ∃ a ∈ A, ∃ b ∈ A, b ≠ 0 ∧ x = a / b) (hQ'T : IsToric Q')
    (hα' : IsInterior Q' (Fin.append α 0))
    (hadj : IntermediateField.adjoin K (Set.range fun i => (t i : K')) = ⊤) :
    ∀ x : K', ∃ a ∈ adjoinMonomials A Q' (appendUnits e t), ∃ b ∈ adjoinMonomials A Q' (appendUnits e t), b ≠ 0 ∧ x = a / b := by
  set B := adjoinMonomials A Q' (appendUnits e t)
  let F : IntermediateField K K' :=
    { carrier := {x | ∃ a ∈ B, ∃ b ∈ B, b ≠ 0 ∧ x = a / b}
      mul_mem' := by
        rintro _ _ ⟨a, ha, b, hb, hb0, rfl⟩ ⟨c, hc, d, hd, hd0, rfl⟩
        exact ⟨a * c, B.mul_mem ha hc, b * d, B.mul_mem hb hd, mul_ne_zero hb0 hd0, by rw [div_mul_div_comm]⟩
      one_mem' := ⟨1, B.one_mem, 1, B.one_mem, one_ne_zero, by simp⟩
      add_mem' := by
        rintro _ _ ⟨a, ha, b, hb, hb0, rfl⟩ ⟨c, hc, d, hd, hd0, rfl⟩
        exact ⟨a * d + b * c, B.add_mem (B.mul_mem ha hd) (B.mul_mem hb hc), b * d, B.mul_mem hb hd,
          mul_ne_zero hb0 hd0, by rw [div_add_div _ _ hb0 hd0]⟩
      zero_mem' := ⟨0, B.zero_mem, 1, B.one_mem, one_ne_zero, by simp⟩
      algebraMap_mem' := by
        intro y
        obtain ⟨a, ha, b, hb, hb0, rfl⟩ := hA y
        refine ⟨algebraMap K K' a, Algebra.subset_adjoin (Or.inl (algebraMap_mem_mapToExtensionField ha)), algebraMap K K' b,
          Algebra.subset_adjoin (Or.inl (algebraMap_mem_mapToExtensionField hb)), by simpa using hb0, by simp⟩
      inv_mem' := by
        rintro _ ⟨a, ha, b, hb, hb0, rfl⟩
        by_cases ha0 : a = 0
        · exact ⟨0, B.zero_mem, 1, B.one_mem, one_ne_zero, by simp [ha0]⟩
        · exact ⟨b, hb, a, ha, ha0, by rw [inv_div]⟩ }
  have hF : IntermediateField.adjoin K (Set.range fun i => (t i : K')) ≤ F := by
    rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    obtain ⟨N, hN⟩ := exists_unitMonomial_mul_mem_adjoinMonomials A e t hQ'T hα' (Fin.append 0 (Pi.single i 1))
    refine ⟨_, hN, unitMonomial (appendUnits e t) (N • Fin.append α 0), unitMonomial_mem_adjoinMonomials A e t (Q'.nsmul_mem hα'.1 N),
      unitMonomial_ne_zero _ _, ?_⟩
    rw [mul_div_cancel_left₀ _ (unitMonomial_ne_zero _ _), ← coe_eq_unitMonomial_appendUnits]
  intro x
  have : x ∈ F := hF (hadj ▸ IntermediateField.mem_top)
  exact this
end

end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization
