import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.DominatedChartAway
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IdealNormDescentAlongLocalProduct
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc
universe u

section
variable {K : Type*}

theorem eq_iSup_finset_of_le_of_forall_le (T : Finset K) (φ : K → ℝ) (hφ : ∀ x, 0 ≤ φ x) {E : ℝ} (h1 : ∀ f ∈ T, φ f ≤ E)
    (h2 : ∀ M : ℝ, (∀ f ∈ T, φ f ≤ M) → E ≤ M) : E = ⨆ f ∈ T, φ f := by
  rcases T.eq_empty_or_nonempty with hT | hT
  · exfalso
    have hlt := h2 (E - 1) (by rw [hT]; simp)
    linarith
  obtain ⟨g, hg, hmax⟩ := T.exists_max_image φ hT
  haveI : Nonempty K := ⟨g⟩
  have hE : E = φ g := le_antisymm (h2 _ hmax) (h1 g hg)
  have hin : ∀ f : K, (⨆ (_ : f ∈ T), φ f) ≤ φ g := by
    intro f
    by_cases hf : f ∈ T
    · rw [ciSup_pos hf]
      exact hmax f hf
    · have : IsEmpty (f ∈ T) := ⟨hf⟩
      rw [Real.iSup_of_isEmpty]
      exact hφ g
  rw [hE]
  apply le_antisymm
  · have hb : BddAbove (Set.range fun f : K => ⨆ (_ : f ∈ T), φ f) :=
      ⟨φ g, by rintro _ ⟨f, rfl⟩; exact hin f⟩
    refine le_trans ?_ (le_ciSup hb g)
    rw [ciSup_pos hg]
  · exact ciSup_le hin
end

variable {Λ K Kh : Type u} [CommRing Λ] [Field K] [Field Kh] [Algebra Λ K] [Algebra Λ Kh] [Algebra K Kh]
  [IsScalarTower Λ K Kh] [FaithfulSMul Λ K] [FaithfulSMul Λ Kh]

theorem exists_isUnitIn_coeff_of_isUnitIn_mvPolynomialEvalCoords (hB : ChartAxioms Λ) (A : Subalgebra Λ K) {n : ℕ} (z : Fin n → Kh) (m : MvPolynomial (Fin n) A)
    {R' : Subalgebra Λ Kh} (hloc : IsLocalSubalgebra R') (hLR : adjoinCoords A z ≤ R') (hu : IsUnitIn R' (mvPolynomialEvalCoords A z m))
    {R : Subalgebra Λ K} (hAR : A ≤ R) (hd : Dominates (comapBase R') R) : ∃ β, IsUnitIn R ((m.coeff β : A) : K) := by
  by_contra hall
  push Not at hall
  have hnon : ∀ β, algebraMap K Kh ((m.coeff β : A) : K) ∈ nonUnitsIn R' := by
    intro β
    have hc : ((m.coeff β : A) : K) ∈ nonUnitsIn (comapBase R') := hd.2 ⟨hAR (m.coeff β).2, hall β⟩
    refine ⟨hc.1, fun hU => hc.2 ⟨hc.1, fun h0 => hU.2.1 (by rw [h0, map_zero]), ?_⟩⟩
    rw [mem_comapBase, map_inv₀]
    exact hU.2.2
  have hmem : mvPolynomialEvalCoords A z m ∈ spanIn R' (nonUnitsIn R') := by
    show (MvPolynomial.eval₂Hom (chartAlgebraMap A) z) m ∈ _
    rw [MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_eq]
    apply Submodule.sum_mem
    intro β _
    have hprod : (∏ i ∈ β.support, z i ^ β i) ∈ R' :=
      Subalgebra.prod_mem _ fun i _ => Subalgebra.pow_mem _ (hLR (coord_mem_adjoinCoords A z i)) _
    have heq : chartAlgebraMap A (m.coeff β) * ∏ i ∈ β.support, z i ^ β i =
        (⟨_, hprod⟩ : R') • (algebraMap K Kh ((m.coeff β : A) : K)) := by
      rw [Subalgebra.smul_def, smul_eq_mul, mul_comm]
      rfl
    rw [heq]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (hnon β))
  rw [hB.nonU_add hloc] at hmem
  exact hmem.2 hu

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IdealNormDescentAlongLocalProduct
