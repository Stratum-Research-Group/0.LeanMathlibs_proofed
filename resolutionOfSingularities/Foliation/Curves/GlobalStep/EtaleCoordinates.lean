import Foliation.Curves.GlobalStep.ZariskiModelSpaces
import Foliation.Compat.Algebra.LogChartLocalProperties
import Foliation.Compat.Regularity.RegularParameters
import Foliation.Curves.GlobalStep.KaehlerBasisFormallyEtale

namespace Foliation.Curves.GlobalStep
open Desingularization.LogRegularModels Compat.Torification Desingularization.SemistableReduction.BirationalAlgebra Compat.Algebra LogCharts

universe u

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

def unitIdealSheaf : IdealSheaf k K := fun R => (R : Set K)

theorem spanIn_singleton_one (R : Subalgebra k K) : spanIn R {1} = (R : Set K) := by
  ext f
  simp only [spanIn, SetLike.mem_coe, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨a, rfl⟩
    rw [Subalgebra.smul_def, smul_eq_mul, mul_one]; exact a.2
  · intro hf
    exact ⟨⟨f, hf⟩, by rw [Subalgebra.smul_def, smul_eq_mul, mul_one]⟩

theorem rad_self_eq_rad_one (R : Subalgebra k K) : radical R (R : Set K) = radical R {(1 : K)} := by
  ext f
  simp only [radical, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hf, -⟩
    exact ⟨hf, 1, by rw [pow_one, spanIn_singleton_one]; exact hf⟩
  · rintro ⟨hf, -⟩
    exact ⟨hf, 1, by rw [pow_one]; exact Submodule.subset_span hf⟩

theorem exists_away_etale_coordinates_of_isRegularLocalRing [Desingularization.PerfectBaseField k] (A R : Subalgebra k K) (hA : IsAffineChart A) (hR : R ∈ spec A)
    [IsRegularLocalRing R] :
    ∃ s ∈ A, IsUnitIn R s ∧ IsAffineChart (away A s) ∧ ∃ (n : ℕ) (x : Fin n → away A s)
      (bx : Module.Basis (Fin n) (away A s) Ω[away A s⁄k]),
        ∀ i, bx i = KaehlerDifferential.D k (away A s) (x i) := by
  have hPt : IsPoint R := ⟨A, hA, hR⟩
  obtain ⟨m, z, hz, hdim⟩ := Desingularization.SemistableReduction.SchemeModels.RegularParameters.exists_regularSystemOfParameters R
  have hsnc : IsRegularWithNormalCrossings (unitIdealSheaf (k := k) (K := K)) R := by
    refine ((LogChartProperties.sncIffRegularParameters k) K unitIdealSheaf R hPt).2 ⟨inferInstance, m, z, ∅, hz, hdim, ?_⟩
    simp only [Finset.prod_empty, OneMemClass.coe_one]
    exact rad_self_eq_rad_one R
  obtain ⟨C, hQ⟩ := hsnc

  have hr : C.r = 0 := by
    obtain ⟨a0, ha0, hord, hrad⟩ := C.bdry
    have h1 : (1 : K) ∈ radical R {((∏ i, C.e i ^ a0 i : Kˣ) : K)} := by
      rw [← hrad]
      exact ⟨R.one_mem, 1, by rw [pow_one]; exact Submodule.subset_span R.one_mem⟩
    obtain ⟨-, n, hn⟩ := h1
    rw [one_pow] at hn
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 hn
    rw [Subalgebra.smul_def, smul_eq_mul] at hc
    have ha00 : a0 = 0 := by
      by_contra hne
      have hmem : ((∏ i, C.e i ^ a0 i : Kˣ) : K) ∈ nonUnits R := by
        rw [C.maxl]; exact Submodule.subset_span (Or.inl ⟨a0, ha0, hne, rfl⟩)
      apply hmem.2
      refine ⟨hmem.1, Units.ne_zero _, ?_⟩
      rw [inv_eq_of_mul_eq_one_left hc]; exact c.2
    by_contra hr0
    have i0 : Fin C.r := ⟨0, Nat.pos_of_ne_zero hr0⟩
    have ha : (Pi.single i0 1 : Fin C.r → ℤ) ∈ C.Q :=
      (hQ _).2 (fun i => by by_cases h : i = i0 <;> simp [h])
    obtain ⟨n, hn⟩ := hord _ ha
    rw [ha00, smul_zero, zero_sub] at hn
    have := (hQ _).1 hn i0
    simp at this

  have hgen : ∃ S : Set K, S.Finite ∧ IsGeneratedOn A (unitIdealSheaf (k := k) (K := K)) S :=
    ⟨{1}, Set.finite_singleton 1, Set.singleton_subset_iff.2 A.one_mem, fun R' _ => (spanIn_singleton_one R').symm⟩
  obtain ⟨s, hsA, hsU, a0', hLC⟩ := (LogChartProperties.existsLogChartNearPoint k) K unitIdealSheaf A R hA hR hgen C
  obtain ⟨hle, hE⟩ := hLC.2.2.2.2.1
  have hP : monomialSubalgebra C.e C.Q C.y C.W = Algebra.adjoin k (Set.range (Sum.elim C.y C.W)) := by
    have : IsEmpty (Fin C.r) := by rw [hr]; infer_instance
    have hm : ∀ a : Fin C.r → ℤ, LogCharts.laurentMonomial C.e a = 1 := fun a => by simp [LogCharts.laurentMonomial]
    apply le_antisymm
    · apply Algebra.adjoin_le
      rintro f ((⟨a, -, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩)
      · rw [hm]; exact Subalgebra.one_mem _
      · exact Algebra.subset_adjoin ⟨Sum.inl i, rfl⟩
      · exact Algebra.subset_adjoin ⟨Sum.inr i, rfl⟩
    · apply Algebra.adjoin_le
      rintro f ⟨(i | i), rfl⟩
      · exact Algebra.subset_adjoin (Or.inl (Or.inr ⟨i, rfl⟩))
      · exact Algebra.subset_adjoin (Or.inr ⟨i, rfl⟩)
  have hv : AlgebraicIndependent k (Sum.elim C.y C.W) :=
    ((LogChartProperties.logCoordSeparatingTranscendenceBasis k) K unitIdealSheaf R hPt C).1.comp Sum.inr Sum.inr_injective
  obtain ⟨x, b, -, hb⟩ := exists_kaehler_basis_of_etale_over_polynomial _ _ hle hE _ hv hP
  let eqv := finSumFinEquiv (m := C.c) (n := C.d)
  refine ⟨s, hsA, hsU, hLC.1, C.c + C.d, fun i => x (eqv.symm i), b.reindex eqv, fun i => ?_⟩
  rw [Module.Basis.reindex_apply, hb]

end
end Foliation.Curves.GlobalStep
