import Desingularization.SemistableReduction.EquivariantFamilies.ValuationMonomialBasis
open Set MvPolynomial IntermediateField
open scoped NNReal

namespace Desingularization.SemistableReduction.EquivariantActions.CoordinateSubstitution
open Desingularization.SemistableReduction.FormalFlows Desingularization.HenselianFunctions Desingularization.SemistableReduction.LocalMonomialization Desingularization.AbsorbingWords.HahnSeriesApproximation Desingularization.SemistableReduction.EquivariantActions.ShiftAction

universe u

variable {k κ : Type u} [Field k] [Field κ] [Algebra k κ]
  {K₀ : IntermediateField k (Desingularization.AbsorbingWords.RealHahnSeries κ)} (C₀ : MonomialChart (normValuation (Desingularization.AbsorbingWords.RealHahnSeries κ)) K₀) {jT : ℕ}
  {T : Fin jT → Desingularization.AbsorbingWords.RealHahnSeries κ} (D : ValuationMonomialBasis C₀.x T)

noncomputable def transformedCoordinates : Fin D.r' ⊕ Fin C₀.c ⊕ Fin (C₀.s + D.c') → Desingularization.AbsorbingWords.RealHahnSeries κ :=
  Sum.elim D.adjustedMonomial (Sum.elim C₀.y (Fin.append C₀.W D.unitMonomial))

noncomputable def monomialCoordinateExpansion (i : Fin C₀.r) : MvPolynomial (Fin D.r' ⊕ Fin C₀.c ⊕ Fin (C₀.s + D.c')) k :=
  (∏ j, X (Sum.inl j) ^ (D.monomialExponent i j).toNat) * ∏ l, X (Sum.inr (Sum.inr (Fin.natAdd C₀.s l))) ^ (D.adjustedUnitExponent i l).toNat

noncomputable def coordinateSubstitution : MvPolynomial C₀.CoordinateIndex k →ₐ[k] MvPolynomial (Fin D.r' ⊕ Fin C₀.c ⊕ Fin (C₀.s + D.c')) k :=
  aeval (Sum.elim (monomialCoordinateExpansion C₀ D) (Sum.elim (fun j => X (Sum.inr (Sum.inl j)))
    (fun l => X (Sum.inr (Sum.inr (Fin.castAdd D.c' l))))))

variable (hu : ∀ o, Sum.elim C₀.x T o ≠ 0)
include hu

theorem aeval_transformedCoordinates_comp_coordinateSubstitution : (aeval (transformedCoordinates C₀ D)).comp (coordinateSubstitution C₀ D) = (aeval C₀.coordinates : MvPolynomial C₀.CoordinateIndex k →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ) := by
  have hx : ∀ i, ‖C₀.x i‖ < 1 := fun i => by
    have := (C₀.x_mem i).2
    rw [normValuation_apply, ← NNReal.coe_lt_coe] at this
    simpa using this
  refine MvPolynomial.algHom_ext fun o => ?_
  rw [AlgHom.comp_apply, coordinateSubstitution, aeval_X, aeval_X]
  rcases o with i | j | l
  · simp only [Sum.elim_inl, monomialCoordinateExpansion, map_mul, map_prod, map_pow, aeval_X, transformedCoordinates, Sum.elim_inr,
      Fin.append_right]
    change _ = C₀.x i
    rw [D.eq_prod_adjustedMonomial_mul_prod_unitMonomial hu i]
    congr 1
    · refine Finset.prod_congr rfl fun j _ => ?_
      rw [← zpow_natCast, Int.toNat_of_nonneg (show 0 ≤ D.monomialExponent i j from (D.hpos i j).le)]
    · refine Finset.prod_congr rfl fun l _ => ?_
      rw [← zpow_natCast, Int.toNat_of_nonneg (D.adjustedUnitExponent_nonneg hu hx i l)]
  · simp [transformedCoordinates, MonomialChart.coordinates]
  · simp [transformedCoordinates, MonomialChart.coordinates, Fin.append_left]

section
variable {θ : Desingularization.AbsorbingWords.RealHahnSeries κ} {G : Polynomial (MvPolynomial C₀.CoordinateIndex k)} (hstd : C₀.IsStandardEtale θ G)
include hstd

theorem monic_map_coordinateSubstitution : (G.map (coordinateSubstitution C₀ D).toRingHom).Monic := hstd.1.map _

theorem aeval_comp_coordinateSubstitution_toRingHom : (aeval (transformedCoordinates C₀ D) : MvPolynomial _ k →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ).toRingHom.comp (coordinateSubstitution C₀ D).toRingHom =
    (aeval C₀.coordinates : MvPolynomial C₀.CoordinateIndex k →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ).toRingHom := by
  rw [← aeval_transformedCoordinates_comp_coordinateSubstitution C₀ D hu]; rfl

theorem eval_map_coordinateSubstitution_eq_zero : ((G.map (coordinateSubstitution C₀ D).toRingHom).map (aeval (transformedCoordinates C₀ D)).toRingHom).eval θ = 0 := by
  rw [Polynomial.map_map, aeval_comp_coordinateSubstitution_toRingHom C₀ D hu hstd]
  exact hstd.2.2.1

theorem normValuation_derivative_eval_map_substitution_eq_one : normValuation (Desingularization.AbsorbingWords.RealHahnSeries κ) ((Polynomial.derivative
    ((G.map (coordinateSubstitution C₀ D).toRingHom).map (aeval (transformedCoordinates C₀ D)).toRingHom)).eval θ) = 1 := by
  rw [Polynomial.map_map, aeval_comp_coordinateSubstitution_toRingHom C₀ D hu hstd]
  exact hstd.2.2.2.1

theorem eq_adjoin_insert_transformedCoordinates (L : IntermediateField k (Desingularization.AbsorbingWords.RealHahnSeries κ)) (hL : L = adjoinTuple K₀ T) :
    L = adjoin k (insert θ (range (transformedCoordinates C₀ D))) := by
  subst hL
  set E := adjoin k (insert θ (range (transformedCoordinates C₀ D)))
  have hE : ∀ o, transformedCoordinates C₀ D o ∈ E := fun o => subset_adjoin k _ (Or.inr ⟨o, rfl⟩)
  have hx'' : ∀ j, D.adjustedMonomial j ∈ E := fun j => hE (Sum.inl j)
  have hζ : ∀ l, D.unitMonomial l ∈ E := fun l => by
    have := hE (Sum.inr (Sum.inr (Fin.natAdd C₀.s l)))
    simpa [transformedCoordinates, Fin.append_right] using this
  have hK0 : ∀ y ∈ K₀, y ∈ adjoinTuple K₀ T := fun y hy => (le_sup_left : K₀ ≤ adjoinTuple K₀ T) hy
  have hR : ∀ y ∈ C₀.R, y ∈ K₀ := fun y hy => localRing_le_toSubalgebra C₀ hy
  have huL : ∀ o, Sum.elim C₀.x T o ∈ adjoinTuple K₀ T := by
    rintro (i | m)
    · exact hK0 _ (hR _ (C₀.x_mem i).1)
    · exact (le_sup_right : adjoin k (range T) ≤ adjoinTuple K₀ T) (subset_adjoin k _ ⟨m, rfl⟩)
  apply le_antisymm
  · refine sup_le ((le_adjoin_root_coordinates hstd).trans (adjoin_le_iff.2 ?_)) (adjoin_le_iff.2 ?_)
    · rintro _ (rfl | ⟨o, rfl⟩)
      · exact subset_adjoin k _ (mem_insert _ _)
      · rcases o with i | j | l
        · change C₀.x i ∈ E
          rw [D.eq_prod_adjustedMonomial_mul_prod_unitMonomial hu i]; exact prod_zpow_mul_prod_zpow_mem _ _ hx'' hζ _ _
        · have := hE (Sum.inr (Sum.inl j)); simpa [transformedCoordinates, MonomialChart.coordinates] using this
        · have := hE (Sum.inr (Sum.inr (Fin.castAdd D.c' l))); simpa [transformedCoordinates, MonomialChart.coordinates, Fin.append_left] using this
    · rintro _ ⟨m, rfl⟩
      rw [D.T_eq_prod_adjustedMonomial hu m]; exact prod_zpow_mul_prod_zpow_mem _ _ hx'' hζ _ _
  · refine adjoin_le_iff.2 ?_
    rintro _ (rfl | ⟨o, rfl⟩)
    · exact hK0 _ (hR _ (root_mem_localRing C₀ hstd))
    · rcases o with j | j | l
      · exact D.adjustedMonomial_mem hu huL j
      · exact hK0 _ (hR _ (C₀.y_mem j).1)
      · simp only [transformedCoordinates, Sum.elim_inr]
        refine Fin.addCases (fun l => ?_) (fun l => ?_) l
        · rw [Fin.append_left]; exact hK0 _ (hR _ (C₀.W_mem l))
        · rw [Fin.append_right]; exact D.unitMonomial_mem hu huL l

end

end Desingularization.SemistableReduction.EquivariantActions.CoordinateSubstitution
