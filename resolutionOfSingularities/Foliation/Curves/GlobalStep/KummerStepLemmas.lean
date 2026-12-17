import Foliation.Curves.GlobalStep.StandardValuationFacts
import Foliation.Algebra.DerivationAlgebraicExtension

namespace Foliation.Curves.GlobalStep
open Desingularization.LogRegularModels Compat.Torification Desingularization.SemistableReduction.BirationalAlgebra Compat.Algebra Statement.CompleteModels

universe u

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem exists_normalisation_subalgebra (y : Subalgebra k K) (L : Type u) [Field L] [Algebra K L] [Algebra k L]
    [IsScalarTower k K L] :
    ∃ Ot : Subalgebra k L, (Ot : Set L) =
      {x | ∃ p : Polynomial K, p.Monic ∧ (∀ j, p.coeff j ∈ y) ∧ p.eval₂ (algebraMap K L) x = 0} := by
  refine ⟨(integralClosure y L).restrictScalars k, ?_⟩
  ext x
  show x ∈ (integralClosure y L).restrictScalars k ↔ _
  rw [Subalgebra.mem_restrictScalars, mem_integralClosure_iff]
  constructor
  · rintro ⟨p, hp, hx⟩
    refine ⟨p.map (y.val : y →+* K), hp.map _, fun j => by rw [Polynomial.coeff_map]; exact (p.coeff j).2, ?_⟩
    rw [Polynomial.eval₂_map]; exact hx
  · rintro ⟨q, hq, hc, hx⟩
    have hl : q ∈ Polynomial.lifts (y.val : y →+* K) := by
      rw [Polynomial.lifts_iff_coeff_lifts]; intro j; exact ⟨⟨_, hc j⟩, rfl⟩
    obtain ⟨p, hpm, -, hpmon⟩ := Polynomial.lifts_and_degree_eq_and_monic hl hq
    refine ⟨p, hpmon, ?_⟩
    rw [← hpm, Polynomial.eval₂_map] at hx; exact hx

theorem finiteDimensional_of_adjoin_kummerRoots {r' m : ℕ} (hm : 0 < m) (L : Type u) [Field L] [Algebra K L] (G : Fin r' → K)
    (n : Fin r' → L) (ζ : L) (hn : ∀ i, n i ^ m = algebraMap K L (G i)) (hζ : IsPrimitiveRoot ζ m)
    (hadj : IntermediateField.adjoin K (insert ζ (Set.range n)) = ⊤) : FiniteDimensional K L := by
  have hint : ∀ x ∈ insert ζ (Set.range n), IsIntegral K x := by
    rintro x (rfl | ⟨i, rfl⟩)
    · refine ⟨Polynomial.X ^ m - Polynomial.C 1, Polynomial.monic_X_pow_sub_C _ hm.ne', ?_⟩
      simp [hζ.pow_eq_one]
    · refine ⟨Polynomial.X ^ m - Polynomial.C (G i), Polynomial.monic_X_pow_sub_C _ hm.ne', ?_⟩
      simp [hn i]
  haveI : Finite (insert ζ (Set.range n) : Set L) := ((Set.finite_range n).insert ζ).to_subtype
  have h := IntermediateField.finiteDimensional_adjoin hint
  rw [hadj] at h
  exact (IntermediateField.topEquiv (F := K) (E := L)).toLinearEquiv.finiteDimensional

theorem exists_derivation_extension_finite [CharZero k] (D : Derivation k K K) (l : K) (L : Type u) [Field L] [Algebra K L]
    [Algebra k L] [IsScalarTower k K L] [FiniteDimensional K L] :
    ∃ δ : Derivation k L L, ∀ a : K, δ (algebraMap K L a) = algebraMap K L (l * D a) := by
  haveI : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  haveI : Algebra.IsAlgebraic K L := Algebra.IsAlgebraic.of_finite K L
  let D0 : Derivation k K L := (Algebra.linearMap K L).compDer (l • D)
  obtain ⟨δ, hδ⟩ := Algebra.exists_derivation_extend_algebraic (R := k) (F := K) (F' := L) (M := L) D0
  refine ⟨δ, fun a => ?_⟩
  have := congrArg (fun D' : Derivation k K L => D' a) hδ
  simpa [D0, Algebra.smul_def] using this

theorem not_isLogCanonicalAt_mul_zero_derivation {L : Type u} [Field L] [Algebra k L] (S : Subalgebra k L) (c : L) :
    ¬ IsLogCanonicalAt k S (fun x => c * (0 : Derivation k L L) x) := by
  rintro (⟨s, -, hs⟩ | h)
  · exact hs (Or.inl (by simp))
  · obtain ⟨z, -, -, hz⟩ := h 1
    apply hz
    simp only [Function.iterate_one, Derivation.zero_apply, mul_zero]
    exact ⟨0, Ideal.zero_mem _, rfl⟩

theorem generator_ne_zero_of_isKummerGoodAt (D : Derivation k K K) (l fπ : K) {r' : ℕ} (L : Type u) [Field L] [Algebra K L]
    [Algebra k L] [IsScalarTower k K L] (n : Fin r' → L) (a : Fin r' → ℕ) (c0 : Fin r' → ℤ)
    (y : Subalgebra k K) (h : IsKummerGoodAt D l fπ L n a c0 y) : l ≠ 0 := by
  rintro rfl
  obtain ⟨Ot, hOt⟩ := exists_normalisation_subalgebra y L
  obtain ⟨M, hM⟩ := Ideal.exists_maximal Ot
  have := ((h Ot hOt).2 M hM).2.2 0 (fun a' => by simp)
  exact not_isLogCanonicalAt_mul_zero_derivation (localizationAt Ot M) _ this.2.2

theorem fg_top_of_isDivisorial (μ : AddValuation K (WithTop ℤ)) (hμ : IsDivisorial k μ) :
    (⊤ : IntermediateField k K).FG := by
  obtain ⟨-, -, A, hfg, -, hfrac, -⟩ := hμ
  obtain ⟨T, hT⟩ := hfg
  refine ⟨T, ?_⟩
  apply eq_top_iff.2
  intro x _
  obtain ⟨a, ha, b, hb, -, rfl⟩ := hfrac x
  have hA : ∀ z ∈ A, z ∈ IntermediateField.adjoin k (T : Set K) := by
    intro z hz
    rw [← hT] at hz
    exact (IntermediateField.algebra_adjoin_le_adjoin k _) hz
  exact div_mem (hA a ha) (hA b hb)

theorem isDivisorial_of_isPrimeDivisorPoint [Desingularization.PerfectBaseField k] {W : Model k K} (hW : IsNormalVariety W) {E : Subalgebra k K}
    (hE : IsPrimeDivisorPoint W E) {ν : AddValuation K (WithTop ℤ)} (hν : IsNormalizedValuationOf ν (E : Set K)) :
    IsDivisorial k ν := by
  obtain ⟨A, hA, hEA, -⟩ := (ChartProperties.normalVarietyProperties k).pt hW hE.1
  obtain ⟨-, -, hic, -⟩ := (ChartProperties.subalgebraSpectrumProperties k).chart hA
  have hAE := ((ChartProperties.subalgebraSpectrumProperties k).spec_iff.1 hEA).2.1
  obtain ⟨P, hP, -, hEq, hloc⟩ := (ChartProperties.subalgebraSpectrumProperties k).atPrime hAE hEA
  refine ⟨val_algebraMap_eq_zero_of_isNormalizedValuationOf hν, hν.2, A, hA.1, hic, hA.2.1, P, hP, ?_, ?_⟩
  · letI := (Subalgebra.inclusion hAE).toRingHom.toAlgebra
    haveI := hloc
    have h1 := IsLocalization.AtPrime.ringKrullDim_eq_height P E
    rw [hE.2] at h1
    exact_mod_cast h1.symm
  · rw [hν.1, localizationSet_eq_localizationAt hP, ← hEq]

end

end Foliation.Curves.GlobalStep
