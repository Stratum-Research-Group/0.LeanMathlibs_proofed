import Desingularization.SemistableReduction.EquivariantFamilies.MonomialDenominators
open Set MvPolynomial IntermediateField
open scoped NNReal

namespace Desingularization.SemistableReduction.EquivariantActions.MonomialRefinement
open Desingularization.SemistableReduction.FormalFlows Desingularization.HenselianFunctions Desingularization.SemistableReduction.LocalMonomialization

universe u

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} (C₀ : MonomialChart (normValuation Ω) K) {jT : ℕ} {T : Fin jT → Ω} (D : PerronBasisData C₀.x T)
  (hu : ∀ o, Sum.elim C₀.x T o ≠ 0)
  {K' : IntermediateField k Ω} {C : MonomialChart (normValuation Ω) K'} {θ : Ω}
  (hCR : C.R = localizationAtCenterSubalgebra (normValuation Ω) (Algebra.adjoin k (insert θ (range (refinedCoordinates C₀ D)))))

section
include hCR

theorem refinedCoordinates_mem_localRing (o) : refinedCoordinates C₀ D o ∈ C.R := by
  rw [hCR]; exact le_localizationAtCenterSubalgebra _ (Algebra.subset_adjoin (mem_insert_of_mem _ ⟨o, rfl⟩))

theorem root_mem_localRing : θ ∈ C.R := by
  rw [hCR]; exact le_localizationAtCenterSubalgebra _ (Algebra.subset_adjoin (mem_insert _ _))

theorem unitMonomial_mem_localRing (l : Fin D.c') : D.unitMonomial l ∈ C.R := by
  have := refinedCoordinates_mem_localRing C₀ D hCR (Sum.inr (Sum.inr (Fin.natAdd C₀.s l)))
  simpa [refinedCoordinates, Fin.append_right] using this

theorem shiftedSmallMonomial_mem_localRing (j : Fin D.r') : D.shiftedSmallMonomial j ∈ C.R := by
  have := refinedCoordinates_mem_localRing C₀ D hCR (Sum.inl j)
  simpa [refinedCoordinates] using this

include hu

theorem normValuation_unitMonomial (l : Fin D.c') : normValuation Ω (D.unitMonomial l) = 1 := D.heq1 l

theorem inv_unitMonomial_mem_localRing (l : Fin D.c') : (D.unitMonomial l)⁻¹ ∈ C.R := C.inv_mem (unitMonomial_mem_localRing C₀ D hCR l) (normValuation_unitMonomial C₀ D hu hCR l)

omit hu hCR in
theorem zpow_mem_localRing {z : Ω} (hz : z ∈ C.R) (hz' : z⁻¹ ∈ C.R) (n : ℤ) : z ^ n ∈ C.R := by
  obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg n
  · rw [zpow_natCast]; exact pow_mem hz _
  · rw [zpow_neg, zpow_natCast, ← inv_pow]; exact pow_mem hz' _

theorem prod_unitMonomial_zpow_mem_localRing (E : Fin D.c' → ℤ) : (∏ l, D.unitMonomial l ^ E l) ∈ C.R :=
  prod_mem fun l _ => zpow_mem_localRing (unitMonomial_mem_localRing C₀ D hCR l) (inv_unitMonomial_mem_localRing C₀ D hu hCR l) _

theorem normValuation_prod_unitMonomial_zpow (E : Fin D.c' → ℤ) : normValuation Ω (∏ l, D.unitMonomial l ^ E l) = 1 := by
  rw [map_prod]; exact Finset.prod_eq_one fun l _ => by rw [map_zpow₀, normValuation_unitMonomial C₀ D hu hCR l, one_zpow]

theorem prod_zpow_mul_prod_zpow_mem_localRing_of_nonneg (A : Fin D.r' → ℤ) (E : Fin D.c' → ℤ) (hA : ∀ j, 0 ≤ A j) :
    (∏ j, D.shiftedSmallMonomial j ^ A j) * ∏ l, D.unitMonomial l ^ E l ∈ C.R := by
  refine mul_mem (prod_mem fun j _ => ?_) (prod_unitMonomial_zpow_mem_localRing C₀ D hu hCR E)
  obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (hA j)
  rw [hn, zpow_natCast]; exact pow_mem (shiftedSmallMonomial_mem_localRing C₀ D hCR j) _

theorem laurentMonomial_mem_localRing_of_basis_repr_nonneg (γ : Fin C₀.r ⊕ Fin jT → ℤ) (hγ : ∀ j, 0 ≤ D.b.repr γ (Sum.inl j)) :
    laurentMonomial (Sum.elim C₀.x T) γ ∈ C.R := by
  rw [D.laurentMonomial_eq_shiftedSmallMonomial_mul_unitMonomial hu γ]; exact prod_zpow_mul_prod_zpow_mem_localRing_of_nonneg C₀ D hu hCR _ _ hγ

theorem monomialCoordinates_mem_localRing (i : Fin C₀.r) : C₀.x i ∈ C.R := by
  rw [D.coord_eq_shiftedSmallMonomial_mul_unitMonomial hu i]; exact prod_zpow_mul_prod_zpow_mem_localRing_of_nonneg C₀ D hu hCR _ _ fun j => (D.hpos i j).le

variable (hxy : C.HasParameters D.shiftedSmallMonomial C₀.y)
include hxy

theorem exists_shiftedSmallMonomial_eq_monomialCoordinates (j : Fin D.r') : ∃ i, D.shiftedSmallMonomial j = C.x i := by
  obtain ⟨hr, -, hx, -⟩ := hxy
  exact ⟨Fin.cast hr.symm j, by rw [hx]; simp⟩

theorem isMonomial_shiftedSmallMonomial (j : Fin D.r') : C.IsMonomial (D.shiftedSmallMonomial j) := by
  obtain ⟨i, hi⟩ := exists_shiftedSmallMonomial_eq_monomialCoordinates C₀ D hu hCR hxy j
  rw [hi]; exact C.isMonomial_monomialCoordinates i

theorem isMonomial_mul_laurentMonomial (e : Ω) (he : e ∈ C.R) (he1 : normValuation Ω e = 1) (γ : Fin C₀.r ⊕ Fin jT → ℤ) :
    C.IsMonomial (e * laurentMonomial (Sum.elim C₀.x T) γ) := by
  rw [D.laurentMonomial_eq_shiftedSmallMonomial_mul_unitMonomial hu γ]
  refine (C.isMonomial_of_valuation_eq_one he he1).mul (MonomialChart.IsMonomial.mul (MonomialChart.IsMonomial.prod _ fun j _ =>
    (isMonomial_shiftedSmallMonomial C₀ D hu hCR hxy j).zpow _) (C.isMonomial_of_valuation_eq_one (prod_unitMonomial_zpow_mem_localRing C₀ D hu hCR _) (normValuation_prod_unitMonomial_zpow C₀ D hu hCR _)))

theorem prod_monomialCoordinates_eq_prod_shiftedSmallMonomial : ∏ i, C.x i = ∏ j, D.shiftedSmallMonomial j := by
  obtain ⟨hr, -, hx, -⟩ := hxy
  simp only [hx]
  exact Fintype.prod_equiv (finCongr hr) _ _ (fun i => rfl)

theorem isAdaptedMonomial_mul_laurentMonomial (e : Ω) (he : e ∈ C.R) (he1 : normValuation Ω e = 1) (γ : Fin C₀.r ⊕ Fin jT → ℤ)
    (hS : normValuation Ω (laurentMonomial (Sum.elim C₀.x T) γ) < 1 → ∀ j, 0 < D.b.repr γ (Sum.inl j))
    (hz : normValuation Ω (laurentMonomial (Sum.elim C₀.x T) γ) = 1 → ∀ j, D.b.repr γ (Sum.inl j) = 0) :
    C.IsAdaptedMonomial (e * laurentMonomial (Sum.elim C₀.x T) γ) := by
  have hw : normValuation Ω (e * laurentMonomial (Sum.elim C₀.x T) γ) = normValuation Ω (laurentMonomial (Sum.elim C₀.x T) γ) := by
    rw [map_mul, he1, one_mul]
  refine ⟨isMonomial_mul_laurentMonomial C₀ D hu hCR hxy e he he1 γ, fun h1 => ?_, fun h1 => ?_⟩
  · rw [hw] at h1
    refine mul_mem he (laurentMonomial_mem_localRing_of_basis_repr_nonneg C₀ D hu hCR γ fun j => ?_)
    rcases h1.lt_or_eq with h | h
    · exact (hS h j).le
    · exact (hz h j).ge
  · rw [hw] at h1
    show e * laurentMonomial (Sum.elim C₀.x T) γ / ∏ i, C.x i ∈ C.R
    rw [prod_monomialCoordinates_eq_prod_shiftedSmallMonomial C₀ D hu hCR hxy, D.laurentMonomial_eq_shiftedSmallMonomial_mul_unitMonomial hu γ]
    have hx0 : ∀ j, D.shiftedSmallMonomial j ≠ 0 := D.shiftedSmallMonomial_ne_zero hu
    have e1 : e * ((∏ j, D.shiftedSmallMonomial j ^ D.b.repr γ (Sum.inl j)) *
        ∏ l, D.unitMonomial l ^ (D.b.repr γ (Sum.inr l) + D.shiftExponent * ∑ j, D.b.repr γ (Sum.inl j))) / ∏ j, D.shiftedSmallMonomial j =
        e * ((∏ j, D.shiftedSmallMonomial j ^ (D.b.repr γ (Sum.inl j) - 1)) *
        ∏ l, D.unitMonomial l ^ (D.b.repr γ (Sum.inr l) + D.shiftExponent * ∑ j, D.b.repr γ (Sum.inl j))) := by
      have : (∏ j, D.shiftedSmallMonomial j ^ (D.b.repr γ (Sum.inl j) - 1)) =
          (∏ j, D.shiftedSmallMonomial j ^ D.b.repr γ (Sum.inl j)) / ∏ j, D.shiftedSmallMonomial j := by
        rw [← Finset.prod_div_distrib]
        exact Finset.prod_congr rfl fun j _ => by rw [zpow_sub_one₀ (hx0 j), div_eq_mul_inv]
      rw [this]; ring
    rw [e1]
    exact mul_mem he (prod_zpow_mul_prod_zpow_mem_localRing_of_nonneg C₀ D hu hCR _ _ fun j => by have := hS h1 j; omega)

end

variable {G : Polynomial (MvPolynomial C₀.CoordinateIndex k)}

include hu hCR in
theorem localRing_le_of_isStandardEtale (hstd : C₀.IsStandardEtale θ G) : C₀.R ≤ C.R := by
  rw [hstd.2.2.2.2, hCR]
  refine localizationAtCenterSubalgebra_le_of_le (Algebra.adjoin_le ?_)
  rintro _ (rfl | ⟨o, rfl⟩)
  · rw [← hCR]; exact root_mem_localRing C₀ D hCR
  · rw [← hCR]
    rcases o with i | j | l
    · exact monomialCoordinates_mem_localRing C₀ D hu hCR i
    · have := refinedCoordinates_mem_localRing C₀ D hCR (Sum.inr (Sum.inl j)); simpa [refinedCoordinates, MonomialChart.coordinates] using this
    · have := refinedCoordinates_mem_localRing C₀ D hCR (Sum.inr (Sum.inr (Fin.castAdd D.c' l)))
      simpa [refinedCoordinates, MonomialChart.coordinates, Fin.append_left] using this

end Desingularization.SemistableReduction.EquivariantActions.MonomialRefinement
