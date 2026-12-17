import Desingularization.MathlibCompat.RingHom
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.MaximalIdealGeneratorsModulo
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.GaussPrimeKrullDim
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.LocalizationAtPoint
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.GaussPointRegularity
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.TorusInvariantNormalization Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.GaussPointCoaction Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.GaussDescent MvPolynomial IsLocalRing
universe u

variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K] {j : ℕ}
variable (R : Subalgebra k K) [IsLocalRing R]

theorem isLocalRing_gaussPoint : IsLocalRing (gaussPoint (j := j) R) := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalAffineChart.isLocalSubalgebra_iff.1 (isLocalSubalgebra_gaussPoint R)

theorem mul_mem_span_maximalIdeal_sq {x y : RationalFunctionField K j}
    (hx : x ∈ Submodule.span (gaussPoint (j := j) R) (algebraMap K (RationalFunctionField K j) '' ((↑) '' ((maximalIdeal R : Ideal R) : Set R))))
    (hy : y ∈ Submodule.span (gaussPoint (j := j) R) (algebraMap K (RationalFunctionField K j) '' ((↑) '' ((maximalIdeal R : Ideal R) : Set R)))) :
    x * y ∈ Submodule.span (gaussPoint (j := j) R)
      (algebraMap K (RationalFunctionField K j) '' ((↑) '' (((maximalIdeal R) ^ 2 : Ideal R) : Set R))) := by
  have h := Submodule.mul_mem_mul hx hy
  rw [Submodule.span_mul_span] at h
  refine Submodule.span_mono ?_ h
  rintro _ ⟨_, ⟨_, ⟨a, ha, rfl⟩, rfl⟩, _, ⟨_, ⟨b, hb, rfl⟩, rfl⟩, rfl⟩
  refine ⟨((a * b : R) : K), ⟨a * b, ?_, rfl⟩, ?_⟩
  · rw [pow_two]; exact Ideal.mul_mem_mul ha hb
  · simp only [Subalgebra.coe_mul, map_mul]

theorem le_card_of_nonUnitsIn_gaussPoint_subset_spanIn (I : Ideal R) {d c : ℕ} (z : Fin d → R) (hz : ∀ i, z i ∈ maximalIdeal R)
    (hind : ∀ r : Fin d → R, ∑ i, r i * z i ∈ I ⊔ maximalIdeal R ^ 2 → ∀ i, r i ∈ maximalIdeal R)
    (y : Fin c → RationalFunctionField K j) (hyN : ∀ i, y i ∈ nonUnitsIn (gaussPoint (j := j) R))
    (hm : nonUnitsIn (gaussPoint (j := j) R) ⊆
      spanIn (gaussPoint (j := j) R) (algebraMap K (RationalFunctionField K j) '' ((↑) '' (I : Set R)) ∪ Set.range y)) : d ≤ c := by
  have := isLocalRing_gaussPoint (j := j) R
  let SP : Ideal R → Submodule (gaussPoint (j := j) R) (RationalFunctionField K j) :=
    fun A => Submodule.span (gaussPoint (j := j) R) (algebraMap K (RationalFunctionField K j) '' ((↑) '' (A : Set R)))
  have hSPm : ∀ {A B : Ideal R}, A ≤ B → SP A ≤ SP B := fun h =>
    Submodule.span_mono (Set.image_mono (Set.image_mono h))
  have step1 : ∀ k, ∃ u ∈ SP I, ∃ a : Fin c → gaussPoint (j := j) R, u + ∑ i, a i • y i = algebraMap K (RationalFunctionField K j) (z k) := by
    intro k
    have hzN : algebraMap K (RationalFunctionField K j) (z k : K) ∈ nonUnitsIn (gaussPoint (j := j) R) := by
      refine ⟨algebraMap_mem_gaussPoint R (z k).2, fun h => ?_⟩
      have h2 := (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalAffineChart.isUnitIn_iff_isUnit (z k)).1 (isUnitIn_of_isUnitIn_gaussPoint R h)
      exact (IsLocalRing.mem_maximalIdeal _).1 (hz k) h2
    have h := hm hzN
    unfold spanIn at h
    rw [SetLike.mem_coe, Submodule.span_union, Submodule.mem_sup] at h
    obtain ⟨u, hu, v, hv, e⟩ := h
    rw [Submodule.mem_span_range_iff_exists_fun] at hv
    obtain ⟨a, ha⟩ := hv
    exact ⟨u, hu, a, by rw [ha, e]⟩
  choose u hu a ha using step1
  by_contra hlt
  push Not at hlt
  let w : Fin d → Fin c → ResidueField (gaussPoint (j := j) R) := fun k i => residue (gaussPoint (j := j) R) (a k i)
  have hnli : ¬ LinearIndependent (ResidueField (gaussPoint (j := j) R)) w := fun h => by
    have := h.fintype_card_le_finrank
    simp only [Fintype.card_fin, Module.finrank_fin_fun] at this
    omega
  obtain ⟨g, hg, k0, hk0⟩ := Fintype.not_linearIndependent_iff.1 hnli
  choose b hb using fun k => IsLocalRing.residue_surjective (R := gaussPoint (j := j) R) (g k)
  let J : Ideal R := I ⊔ maximalIdeal R ^ 2
  let X : RationalFunctionField K j := ∑ k, b k • algebraMap K (RationalFunctionField K j) (z k : K)
  have hX : X ∈ SP J := by
    have e : X = ∑ k, b k • u k + ∑ i, (∑ k, b k * a k i) • y i := by
      simp only [X, ← ha, smul_add, Finset.sum_add_distrib, Finset.smul_sum, smul_smul, Finset.sum_smul]
      rw [Finset.sum_comm (f := fun x y => (b x * a x y) • _)]
    rw [e]
    refine add_mem (Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (hSPm le_sup_left (hu k))) ?_
    refine Submodule.sum_mem _ fun i _ => ?_
    have hs : (∑ k, b k * a k i) ∈ maximalIdeal (gaussPoint (j := j) R) := by
      rw [← residue_eq_zero_iff, (residue (gaussPoint (j := j) R)).map_finsetSum]
      have := congrFun hg i
      simpa [w, hb, Finset.sum_apply] using this
    have hsN : ((∑ k, b k * a k i : gaussPoint (j := j) R) : RationalFunctionField K j) ∈ nonUnitsIn (gaussPoint (j := j) R) :=
      ⟨SetLike.coe_mem _, fun h => (IsLocalRing.mem_maximalIdeal _).1 hs ((Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalAffineChart.isUnitIn_iff_isUnit _).1 h)⟩
    rw [Subalgebra.smul_def, smul_eq_mul]
    exact hSPm le_sup_right (mul_mem_span_maximalIdeal_sq R (mem_spanIn_maximalIdeal_of_mem_nonUnitsIn R hsN) (mem_spanIn_maximalIdeal_of_mem_nonUnitsIn R (hyN i)))
  have hbm : ∀ k, ∃ β δ : MvPolynomial (Fin j) R, reduction R δ ≠ 0 ∧ (b k : RationalFunctionField K j) = evalPolynomial R β / evalPolynomial R δ := by
    intro k; obtain ⟨β, δ, hδ, e⟩ := (b k).2; exact ⟨β, δ, hδ, e⟩
  choose β δ hδ hbe using hbm
  let Δ := ∏ k, δ k
  have hΔ : reduction R Δ ≠ 0 := by
    rw [map_prod]; exact Finset.prod_ne_zero_iff.2 fun k _ => hδ k
  let γ : Fin d → MvPolynomial (Fin j) R := fun k => β k * ∏ l ∈ Finset.univ.erase k, δ l
  have heq : ∀ k, (b k : RationalFunctionField K j) * evalPolynomial R Δ = evalPolynomial R (γ k) := by
    intro k
    show _ * evalPolynomial R (∏ k, δ k) = evalPolynomial R (β k * ∏ l ∈ Finset.univ.erase k, δ l)
    rw [hbe k, ← Finset.mul_prod_erase Finset.univ δ (Finset.mem_univ k), map_mul, ← mul_assoc,
      div_mul_cancel₀ _ (evalPolynomial_ne_zero_of_reduction_ne_zero R (hδ k)), map_mul]
  let F : MvPolynomial (Fin j) R := ∑ k, C (z k) * γ k
  have hF : evalPolynomial R F ∈ spanIn (gaussPoint (j := j) R) (algebraMap K (RationalFunctionField K j) '' ((↑) '' (J : Set R))) := by
    have e : evalPolynomial R F = (⟨evalPolynomial R Δ, (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.GaussPrime.evalGaussPoint R Δ).2⟩ : gaussPoint (j := j) R) • X := by
      rw [Subalgebra.smul_def, smul_eq_mul]
      simp only [F, X, map_sum, map_mul, evalPolynomial_C, Finset.mul_sum, Subalgebra.smul_def, smul_eq_mul, ← heq]
      exact Finset.sum_congr rfl fun k _ => by ring
    rw [e]; exact Submodule.smul_mem _ _ hX
  have hco : ∀ α k, (γ k).coeff α ∈ maximalIdeal R := by
    intro α
    refine hind (fun k => (γ k).coeff α) ?_
    have e : ∑ k, (γ k).coeff α * z k = F.coeff α := by
      simp only [F, coeff_sum, coeff_C_mul]
      exact Finset.sum_congr rfl fun k _ => mul_comm _ _
    rw [e]; exact coeff_mem_of_evalPolynomial_mem_spanIn R J F hF α
  have hred : reduction R (γ k0) = 0 := by
    ext α; rw [reduction, coeff_map, MvPolynomial.coeff_zero_apply, residue_eq_zero_iff]; exact hco α k0
  have hbk : (b k0 : RationalFunctionField K j) = evalPolynomial R (γ k0) / evalPolynomial R Δ := by
    rw [← heq k0, mul_div_cancel_right₀ _ (evalPolynomial_ne_zero_of_reduction_ne_zero R hΔ)]
  have hnu := div_mem_nonUnitsIn_gaussPoint R hred hΔ
  rw [← hbk] at hnu
  apply hnu.2
  rw [Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalAffineChart.isUnitIn_iff_isUnit]
  by_contra hn
  apply hk0
  rw [← hb k0]
  exact (residue_eq_zero_iff _).2 ((IsLocalRing.mem_maximalIdeal _).2 hn)

end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.GaussPointRegularity
