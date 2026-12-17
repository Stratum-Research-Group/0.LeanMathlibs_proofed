import Desingularization.NoetherNormalization.WeightEquationPolynomial

open Polynomial IntermediateField

namespace Desingularization.FiniteGeneration.WeightedIntegrality

variable {κ : Type*} [Field κ] {m : ℕ}

variable {K L : Type*} [Field K] [Field L] [Algebra (MvPolynomial (Fin m) κ) K] [IsFractionRing (MvPolynomial (Fin m) κ) K] [Algebra K L]
  [Algebra (MvPolynomial (Fin m) κ) L] [IsScalarTower (MvPolynomial (Fin m) κ) K L] [FiniteDimensional K L]

lemma exists_trace_totalDegree_le {N : ℕ} {y : L} (hy : IsWeightedIntegral (κ := κ) (σ := Fin m) N y) :
    ∃ g : (MvPolynomial (Fin m) κ), algebraMap (MvPolynomial (Fin m) κ) K g = Algebra.trace K L y ∧ g.totalDegree ≤ N := by
  obtain ⟨s, f, hf, heq⟩ := hy
  have hP : Polynomial.aeval y (weightEquationPolynomial f) = 0 := by rw [aeval_weightEquationPolynomial, heq]
  have hint : IsIntegral (MvPolynomial (Fin m) κ) y := ⟨weightEquationPolynomial f, monic_weightEquationPolynomial f, by rw [← Polynomial.aeval_def, hP]⟩
  have hinj : Function.Injective (algebraMap (MvPolynomial (Fin m) κ) L) := by
    rw [IsScalarTower.algebraMap_eq (MvPolynomial (Fin m) κ) K L]
    exact (algebraMap K L).injective.comp (IsFractionRing.injective _ K)
  haveI : Module.IsTorsionFree (MvPolynomial (Fin m) κ) L :=
    Module.isTorsionFree_iff_algebraMap_injective.2 hinj
  obtain ⟨Q', hQ'⟩ := minpoly.isIntegrallyClosed_dvd hint hP
  have hmon := minpoly.monic hint
  have hQ'm : Q'.Monic := by
    have := monic_weightEquationPolynomial f; rw [hQ'] at this; exact hmon.of_mul_monic_left this
  have hWeightedDegreeBounded : IsWeightedDegreeBounded N (minpoly (MvPolynomial (Fin m) κ) y) := isWeightedDegreeBounded_of_mul hmon hQ'm (by rw [← hQ']; exact isWeightedDegreeBounded_weightEquationPolynomial f hf)
  have hr : 0 < (minpoly (MvPolynomial (Fin m) κ) y).natDegree := minpoly.natDegree_pos hint
  have hnc : ((minpoly (MvPolynomial (Fin m) κ) y).nextCoeff).totalDegree ≤ N := by
    rw [Polynomial.nextCoeff, if_neg hr.ne']
    obtain ⟨r, hr'⟩ : ∃ r, (minpoly (MvPolynomial (Fin m) κ) y).natDegree = r + 1 :=
      ⟨_, (Nat.succ_pred_eq_of_pos hr).symm⟩
    have := hWeightedDegreeBounded r (by omega)
    rw [hr'] at this ⊢
    rw [Nat.add_sub_cancel]
    rw [add_mul, one_mul] at this
    omega
  refine ⟨(Module.finrank K⟮y⟯ L : (MvPolynomial (Fin m) κ)) * -(minpoly (MvPolynomial (Fin m) κ) y).nextCoeff, ?_, ?_⟩
  · rw [_root_.trace_eq_finrank_mul_minpoly_nextCoeff,
      minpoly.isIntegrallyClosed_eq_field_fractions' K hint,
      Polynomial.nextCoeff_map (IsFractionRing.injective (MvPolynomial (Fin m) κ) K)]
    simp
  · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [← map_natCast MvPolynomial.C, MvPolynomial.totalDegree_C, zero_add,
      MvPolynomial.totalDegree_neg]
    exact hnc

theorem exists_basis_repr_totalDegree_le_of_isSeparable [Algebra.IsSeparable K L] : ∃ (n : ℕ) (f : Module.Basis (Fin n) K L) (c : ℕ),
    ∀ (N : ℕ) (a : L), IsWeightedIntegral (κ := κ) (σ := Fin m) N a → ∀ j, ∃ g : (MvPolynomial (Fin m) κ),
      algebraMap (MvPolynomial (Fin m) κ) K g = f.repr a j ∧ g.totalDegree ≤ N + c := by
  classical
  set b0 := Module.finBasis K L
  obtain ⟨y, hy0, hyint⟩ := exists_integral_multiples (MvPolynomial (Fin m) κ) K (Finset.univ.image b0)
  have hyK : algebraMap (MvPolynomial (Fin m) κ) K y ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective (MvPolynomial (Fin m) κ) K)).2 hy0
  let b := b0.unitsSMul (fun _ => Units.mk0 _ hyK)
  have hbint : ∀ j, IsIntegral (MvPolynomial (Fin m) κ) (b j) := by
    intro j
    have := hyint (b0 j) (Finset.mem_image_of_mem _ (Finset.mem_univ j))
    rw [Module.Basis.unitsSMul_apply, Units.smul_def, Units.val_mk0, algebraMap_smul]; exact this
  choose M hM using fun j => exists_isWeightedIntegral_of_isIntegral (κ := κ) (hbint j)
  refine ⟨_, (Algebra.traceForm K L).dualBasis (traceForm_nondegenerate K L) b, ∑ j, M j, ?_⟩
  intro N a ha j
  have hw : IsWeightedIntegral (κ := κ) (σ := Fin m) (N + ∑ j, M j) (a * b j) :=
    isWeightedIntegral_mul ha (isWeightedIntegral_mono (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)) (hM j))
  obtain ⟨g, hg, hgd⟩ := exists_trace_totalDegree_le (K := K) hw
  refine ⟨g, ?_, hgd⟩
  rw [LinearMap.BilinForm.dualBasis_repr_apply, Algebra.traceForm_apply, hg]

end Desingularization.FiniteGeneration.WeightedIntegrality
