import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.AdjoinVariablesEval
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart
universe u

attribute [local instance] MvPolynomial.algebraMvPolynomial in
theorem laurentLocalizationIntegrallyClosed (k : Type u) [CommRing k] : LaurentLocalizationIntegrallyClosed k := by
  intro K K' _ _ _ _ _ _ l t ht hadj A hAn hAf g hg hg0 x hx
  classical
  set B' := Algebra.adjoin k ((mapToExtensionField (K' := K') A : Set K') ∪ {(algebraMap K K' g)⁻¹} ∪
      Set.range (fun i => (t i : K')) ∪ Set.range (fun i => ((t i)⁻¹ : K'ˣ) : Fin l → K')) with hB'
  set C := adjoinInv A g with hC
  have hCn := mem_adjoinInv_of_isIntegral A hAn hg hg0
  set xt : Fin l → K' := fun i => (t i : K') with hxt
  set m : K' := ∏ i, xt i with hm
  have hm0 : m ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun i _ => Units.ne_zero _)
  have htC : ∀ i, xt i ∈ adjoinVariables t C := fun i => Algebra.subset_adjoin (Or.inr ⟨i, rfl⟩)
  have hmC : m ∈ adjoinVariables t C := Subalgebra.prod_mem _ (fun i _ => htC i)
  have hAC : ∀ a ∈ A, a ∈ C := fun a ha => Algebra.subset_adjoin (Or.inl ha)
  have hgC : g⁻¹ ∈ C := Algebra.subset_adjoin (Or.inr rfl)
  have hupC : ∀ c ∈ C, algebraMap K K' c ∈ adjoinVariables t C :=
    fun c hc => Algebra.subset_adjoin (Or.inl ⟨c, hc, rfl⟩)
  have hshift : ∀ b ∈ B', ∃ N : ℕ, m ^ N * b ∈ adjoinVariables t C := by
    let P : Subalgebra k K' :=
      { carrier := {y | ∃ N : ℕ, m ^ N * y ∈ adjoinVariables t C}
        mul_mem' := by
          rintro y z ⟨N, hN⟩ ⟨M, hM⟩
          refine ⟨N + M, ?_⟩
          have : m ^ (N + M) * (y * z) = (m ^ N * y) * (m ^ M * z) := by ring
          rw [this]; exact (adjoinVariables t C).mul_mem hN hM
        add_mem' := by
          rintro y z ⟨N, hN⟩ ⟨M, hM⟩
          refine ⟨N + M, ?_⟩
          have : m ^ (N + M) * (y + z) = m ^ M * (m ^ N * y) + m ^ N * (m ^ M * z) := by ring
          rw [this]
          exact (adjoinVariables t C).add_mem ((adjoinVariables t C).mul_mem ((adjoinVariables t C).pow_mem hmC M) hN)
            ((adjoinVariables t C).mul_mem ((adjoinVariables t C).pow_mem hmC N) hM)
        algebraMap_mem' := fun c => ⟨0, by rw [pow_zero, one_mul]; exact (adjoinVariables t C).algebraMap_mem c⟩ }
    have hle : B' ≤ P := by
      apply Algebra.adjoin_le
      rintro y (((⟨a, ha, rfl⟩ | rfl) | ⟨i, rfl⟩) | ⟨i, rfl⟩)
      · exact ⟨0, by rw [pow_zero, one_mul]; exact hupC a (hAC a ha)⟩
      · refine ⟨0, ?_⟩
        rw [pow_zero, one_mul, ← map_inv₀]; exact hupC _ hgC
      · exact ⟨0, by rw [pow_zero, one_mul]; exact htC i⟩
      · refine ⟨1, ?_⟩
        show m ^ 1 * (((t i)⁻¹ : K'ˣ) : K') ∈ adjoinVariables t C
        have e1 : m ^ 1 * (((t i)⁻¹ : K'ˣ) : K') = ∏ j ∈ Finset.univ.erase i, xt j := by
          rw [pow_one, hm, ← Finset.mul_prod_erase Finset.univ xt (Finset.mem_univ i),
            Units.val_inv_eq_inv_val]
          field_simp
          simp only [hxt]
          ring
        rw [e1]; exact Subalgebra.prod_mem _ (fun j _ => htC j)
    exact fun b hb => hle hb
  obtain ⟨N, hN⟩ := exists_isIntegral_pow_mul_of_isIntegral (adjoinVariables t C) B' hmC hshift hx
  set y := m ^ N * x with hy
  obtain ⟨P0, hP0m, hP0⟩ := hN
  have hCtK : ∀ c ∈ adjoinVariables t C, c ∈ Algebra.adjoin K (Set.range xt) := by
    intro c hc
    obtain ⟨Q, rfl⟩ := exists_mvPolynomialEvalHom_eq_of_mem_adjoinVariables t C c hc
    rw [mvPolynomialEvalHom_eq_aeval_map, Algebra.adjoin_range_eq_range_aeval]
    exact ⟨_, rfl⟩
  obtain ⟨P, hP⟩ := exists_aeval_eq_of_monic_eval_eq_zero t ht hadj y (P0.map (algebraMap (adjoinVariables t C) K')) (hP0m.map _)
    (fun i => by rw [Polynomial.coeff_map]; exact hCtK _ (P0.coeff i).2)
    (by rw [Polynomial.eval_map]; exact hP0)
  have hlift : ∀ i, ∃ Q : MvPolynomial (Fin l) C, mvPolynomialEvalHom t C Q = ((P0.coeff i : adjoinVariables t C) : K') :=
    fun i => exists_mvPolynomialEvalHom_eq_of_mem_adjoinVariables t C _ (P0.coeff i).2
  choose Qc hQc using hlift
  set n := P0.natDegree with hn
  let Qp : Polynomial (MvPolynomial (Fin l) C) :=
    Polynomial.X ^ n + ∑ i : Fin n, Polynomial.C (Qc i) * Polynomial.X ^ (i : ℕ)
  have hQpm : Qp.Monic := Polynomial.monic_X_pow_add (Polynomial.degree_sum_fin_lt _)
  have hinj := (algebraicIndependent_iff_injective_aeval.mp ht)
  have hPint : IsIntegral (MvPolynomial (Fin l) C) P := by
    refine ⟨Qp, hQpm, hinj ?_⟩
    rw [map_zero]
    have hcomp : ((MvPolynomial.aeval xt).toRingHom).comp
        (algebraMap (MvPolynomial (Fin l) C) (MvPolynomial (Fin l) K)) = mvPolynomialEvalHom t C := by
      refine RingHom.ext (fun Q => ?_)
      rw [mvPolynomialEvalHom_eq_aeval_map]; rfl
    show (MvPolynomial.aeval xt).toRingHom (Polynomial.eval₂ _ P Qp) = 0
    rw [Polynomial.hom_eval₂, hcomp]
    simp only [Qp, Polynomial.eval₂_add, Polynomial.eval₂_X_pow, Polynomial.eval₂_finsetSum,
      Polynomial.eval₂_mul, Polynomial.eval₂_C, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, hQc]
    have h0 := hP0
    rw [Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ, hP0m.coeff_natDegree, map_one,
      one_mul] at h0
    rw [hP, ← h0, Finset.sum_range, add_comm]
    rfl
  have hcoef : ∀ d, P.coeff d ∈ C := fun d =>
    hCn _ (MvPolynomial.isIntegral_iff_isIntegral_coeff.mp hPint d)
  have hyC : y ∈ adjoinVariables t C := by
    have hrange : P ∈ Set.range (MvPolynomial.map C.val.toRingHom) := by
      rw [MvPolynomial.mem_range_map_iff_coeffs_subset]
      intro c hc
      obtain ⟨d, -, rfl⟩ := MvPolynomial.mem_coeffs_iff.mp hc
      exact ⟨⟨_, hcoef d⟩, rfl⟩
    obtain ⟨Q0, hQ0⟩ := hrange
    rw [← hP, ← hQ0, ← mvPolynomialEvalHom_eq_aeval_map]
    exact mvPolynomialEvalHom_mem_adjoinVariables t C Q0
  have hCB : adjoinVariables t C ≤ B' := by
    apply Algebra.adjoin_le
    rintro _ (⟨c, hc, rfl⟩ | ⟨i, rfl⟩)
    · have hle : C ≤ B'.comap (IsScalarTower.toAlgHom k K K') := by
        apply Algebra.adjoin_le
        rintro a (ha | rfl)
        · exact Algebra.subset_adjoin (Or.inl (Or.inl (Or.inl ⟨a, ha, rfl⟩)))
        · show (IsScalarTower.toAlgHom k K K') g⁻¹ ∈ B'
          rw [IsScalarTower.coe_toAlgHom', map_inv₀]
          exact Algebra.subset_adjoin (Or.inl (Or.inl (Or.inr rfl)))
      exact hle hc
    · exact Algebra.subset_adjoin (Or.inl (Or.inr ⟨i, rfl⟩))
  have hminv : m⁻¹ ∈ B' := by
    rw [hm, ← Finset.prod_inv_distrib]
    refine Subalgebra.prod_mem _ (fun i _ => ?_)
    have : (xt i)⁻¹ = (((t i)⁻¹ : K'ˣ) : K') := by rw [Units.val_inv_eq_inv_val]
    rw [this]; exact Algebra.subset_adjoin (Or.inr ⟨i, rfl⟩)
  have hxy : x = y * (m⁻¹) ^ N := by
    rw [hy, inv_pow, mul_comm (m ^ N), mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hm0), mul_one]
  rw [hxy]
  exact B'.mul_mem (hCB hyC) (B'.pow_mem hminv N)

end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization
