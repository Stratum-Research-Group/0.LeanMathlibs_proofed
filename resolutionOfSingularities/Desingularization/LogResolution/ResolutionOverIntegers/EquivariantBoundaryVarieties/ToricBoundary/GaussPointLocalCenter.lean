import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.TorusCoactionHomogeneous
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.GaussPointCoaction
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizationInvariant Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.TorusInvariantNormalization MvPolynomial DirectSum IsLocalRing Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LogRegularLocus
universe u
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K] {j : ℕ}

theorem mem_nonUnitsIn_of_sum_mem_nonUnitsIn_gaussPoint (hB : ChartAxioms k) {R : Subalgebra k K} [IsLocalRing R] (s : Finset (Fin j → ℤ))
    (c : (Fin j → ℤ) → K) (hc : ∀ l, c l ∈ R)
    (h : ∑ l ∈ s, algebraMap K (RationalFunctionField K j) (c l) * Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.TorusInvariantNormalization.laurentMonomial l ∈ nonUnitsIn (gaussPoint (j := j) R)) : ∀ l ∈ s, c l ∈ nonUnitsIn R := by
  classical
  intro l0 hl0
  refine ⟨hc l0, fun hu => h.2 ?_⟩
  obtain ⟨M, hM⟩ := exists_bound_neg_le s
  have hn : ∀ l ∈ s, ∀ i, 0 ≤ (l + (constDegree M : Fin j → ℤ)) i := fun l hl i => by
    have := hM l hl i; simp only [Pi.add_apply, constDegree]; omega
  have hM0 : ∀ i, 0 ≤ (constDegree M : Fin j → ℤ) i := fun i => by simp [constDegree]
  set P : MvPolynomial (Fin j) R := ∑ l ∈ s, MvPolynomial.monomial (degreeToExp (l + constDegree M)) ⟨c l, hc l⟩ with hP
  have e1 : evalPolynomial R P = Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.TorusInvariantNormalization.laurentMonomial (constDegree M) * ∑ l ∈ s, algebraMap K (RationalFunctionField K j) (c l) * Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.TorusInvariantNormalization.laurentMonomial l := by
    rw [hP, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l hl => ?_
    rw [evalPolynomial_monomial, expToDegree_degreeToExp (hn l hl), laurentMonomial_add]; ring
  have e2 : evalPolynomial (j := j) R (MvPolynomial.monomial (degreeToExp (constDegree M)) 1) = Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.TorusInvariantNormalization.laurentMonomial (constDegree M) := by
    rw [evalPolynomial_monomial, expToDegree_degreeToExp hM0]; simp
  have hred : reduction R P ≠ 0 := by
    intro h0
    have := congrArg (coeff (degreeToExp (l0 + constDegree M))) h0
    rw [MvPolynomial.coeff_zero_apply, hP, map_sum, coeff_sum] at this
    simp only [reduction, map_monomial, coeff_monomial] at this
    rw [Finset.sum_eq_single l0] at this
    · rw [if_pos rfl] at this
      exact (residue_ne_zero_iff_isUnit _).2 ((hB.isU_iff ⟨c l0, hc l0⟩).1 hu) this
    · intro l hl hne
      rw [if_neg]
      intro e; apply hne
      have := congrArg expToDegree e
      rw [expToDegree_degreeToExp (hn l hl), expToDegree_degreeToExp (hn l0 hl0)] at this
      exact add_right_cancel this
    · intro h; exact absurd hl0 h
  have hm : reduction (j := j) R (MvPolynomial.monomial (degreeToExp (constDegree M)) 1) ≠ 0 := by
    rw [reduction, map_monomial, map_one, Ne, monomial_eq_zero]; exact one_ne_zero
  have e3 : ∑ l ∈ s, algebraMap K (RationalFunctionField K j) (c l) * Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.TorusInvariantNormalization.laurentMonomial l = evalPolynomial R P / evalPolynomial R (MvPolynomial.monomial (degreeToExp (constDegree M)) 1) := by
    rw [e1, e2]; exact eq_div_of_mul_eq (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.TorusInvariantNormalization.laurentMonomial_ne_zero _) (by ring)
  rw [e3]; exact isUnitIn_gaussPoint_div R hred hm

variable (G : TorusGrading k K j)

theorem exists_mem_spec_isLocalOver_gaussPoint (hB : ChartAxioms k) {A R : Subalgebra k K} [IsLocalRing R] (hA : G.IsHomogeneous A) (hRA : R ∈ spec A) :
    ∃ R₁, R₁ ∈ spec A ∧ IsLocalOver (coactionAlgHom G) (gaussPoint (j := j) R) R₁ := by
  have hAR : A ≤ R := ((hB.spec_iff.1 hRA).2).1
  set S := (gaussPoint (j := j) R).comap (coactionAlgHom G) with hS
  have hloc : IsLocalSubalgebra S := by
    intro x hx
    have hx' : coactionAlgHom G x ∈ gaussPoint (j := j) R := hx
    rcases isLocalSubalgebra_gaussPoint R _ hx' with h | h
    · left
      exact ⟨hx, fun h0 => h.2.1 (by rw [h0, map_zero]), by
        show coactionAlgHom G x⁻¹ ∈ gaussPoint (j := j) R; rw [map_inv₀]; exact h.2.2⟩
    · right
      have e : coactionAlgHom G (1 - x) = 1 - coactionAlgHom G x := by rw [map_sub, map_one]
      exact ⟨S.sub_mem S.one_mem hx, fun h0 => h.2.1 (by rw [← e, h0, map_zero]), by
        show coactionAlgHom G (1 - x)⁻¹ ∈ gaussPoint (j := j) R; rw [map_inv₀, e]; exact h.2.2⟩
  have hAS : A ≤ S := fun a ha => by
    show coactionAlgHom G a ∈ gaussPoint (j := j) R
    exact laurentExtension_le_gaussPoint hAR (by rw [← laurentExtension_coactionAlgHom_eq_inclusionAlgHom G hA]; exact apply_mem_laurentExtension ha)
  obtain ⟨R₁, ⟨hR₁, hdom⟩, -⟩ := hB.centre hloc hAS
  refine ⟨R₁, hR₁, fun x hx => hdom.1 hx, fun x hx => ?_⟩
  have hx' := hdom.2 hx
  refine ⟨hx'.1, fun hu => hx'.2 ⟨hx'.1, fun h0 => hu.2.1 (by rw [h0, map_zero]), ?_⟩⟩
  show coactionAlgHom G x⁻¹ ∈ gaussPoint (j := j) R
  rw [map_inv₀]; exact hu.2.2

end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.GaussPointCoaction
