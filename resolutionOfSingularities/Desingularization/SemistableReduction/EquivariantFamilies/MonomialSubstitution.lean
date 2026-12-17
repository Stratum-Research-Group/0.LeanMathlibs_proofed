import Desingularization.SemistableReduction.EquivariantFamilies.PerronBasisData
open Set MvPolynomial IntermediateField
open scoped NNReal

namespace Desingularization.SemistableReduction.EquivariantActions.MonomialRefinement
open Desingularization.SemistableReduction.FormalFlows Desingularization.HenselianFunctions Desingularization.SemistableReduction.LocalMonomialization Desingularization.AbsorbingWords.HahnSeriesApproximation Desingularization.SemistableReduction.EquivariantActions.ShiftAction

universe u

section
variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} (Ch : MonomialChart (normValuation Ω) K)

theorem mem_localRing_of_mem_of_eq_localizationAtCenter {B : Subalgebra k Ω} (hR : (Ch.R : Set Ω) = localizationSetAtCenter (normValuation Ω) B)
    {g : Ω} (hg : g ∈ B) : g ∈ Ch.R := by
  have : g ∈ localizationSetAtCenter (normValuation Ω) B := ⟨g, hg, 1, one_mem _, by simp, by simp⟩
  rw [← hR] at this
  exact this

theorem mem_localRing_of_isStandardEtale {θ : Ω} {G : Polynomial (MvPolynomial Ch.CoordinateIndex k)} (hstd : Ch.IsStandardEtale θ G) : θ ∈ Ch.R := by
  rw [hstd.2.2.2.2]
  exact ⟨θ, Algebra.subset_adjoin (mem_insert _ _), 1, one_mem _, by simp, by simp⟩

theorem le_adjoin_insert_coordinates_of_isStandardEtale {θ : Ω} {G : Polynomial (MvPolynomial Ch.CoordinateIndex k)} (hstd : Ch.IsStandardEtale θ G) :
    K ≤ adjoin k (insert θ (range Ch.coordinates)) := by
  intro f hf
  obtain ⟨B, hB, hR⟩ := Ch.aff
  obtain ⟨g, hg, h, hh, rfl⟩ := (hB.2.2 f).1 hf
  have key : ∀ x ∈ Ch.R, x ∈ adjoin k (insert θ (range Ch.coordinates)) := fun x hx => by
    rw [hstd.2.2.2.2] at hx
    obtain ⟨g', hg', h', hh', -, rfl⟩ := hx
    exact div_mem (algebra_adjoin_le_adjoin k _ hg') (algebra_adjoin_le_adjoin k _ hh')
  exact div_mem (key _ (mem_localRing_of_mem_of_eq_localizationAtCenter Ch hR hg)) (key _ (mem_localRing_of_mem_of_eq_localizationAtCenter Ch hR hh))

end

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
  {K₀ : IntermediateField k (Ω)} (C₀ : MonomialChart (normValuation (Ω)) K₀) {jT : ℕ}
  {T : Fin jT → Ω} (D : PerronBasisData C₀.x T)

noncomputable def refinedCoordinates : Fin D.r' ⊕ Fin C₀.c ⊕ Fin (C₀.s + D.c') → Ω :=
  Sum.elim D.shiftedSmallMonomial (Sum.elim C₀.y (Fin.append C₀.W D.unitMonomial))

noncomputable def coordinateAsMonomial (i : Fin C₀.r) : MvPolynomial (Fin D.r' ⊕ Fin C₀.c ⊕ Fin (C₀.s + D.c')) k :=
  (∏ j, X (Sum.inl j) ^ (D.exponentOfSmall i j).toNat) * ∏ l, X (Sum.inr (Sum.inr (Fin.natAdd C₀.s l))) ^ (D.shiftedUnitExponent i l).toNat

noncomputable def monomialSubstitution : MvPolynomial C₀.CoordinateIndex k →ₐ[k] MvPolynomial (Fin D.r' ⊕ Fin C₀.c ⊕ Fin (C₀.s + D.c')) k :=
  aeval (Sum.elim (coordinateAsMonomial C₀ D) (Sum.elim (fun j => X (Sum.inr (Sum.inl j)))
    (fun l => X (Sum.inr (Sum.inr (Fin.castAdd D.c' l))))))

variable (hu : ∀ o, Sum.elim C₀.x T o ≠ 0)
include hu

theorem aeval_refinedCoordinates_comp_monomialSubstitution : (aeval (refinedCoordinates C₀ D)).comp (monomialSubstitution C₀ D) = (aeval C₀.coordinates : MvPolynomial C₀.CoordinateIndex k →ₐ[k] Ω) := by
  have hx : ∀ i, ‖C₀.x i‖ < 1 := fun i => by
    have := (C₀.x_mem i).2
    rw [normValuation_apply, ← NNReal.coe_lt_coe] at this
    simpa using this
  refine MvPolynomial.algHom_ext fun o => ?_
  rw [AlgHom.comp_apply, monomialSubstitution, aeval_X, aeval_X]
  rcases o with i | j | l
  · simp only [Sum.elim_inl, coordinateAsMonomial, map_mul, map_prod, map_pow, aeval_X, refinedCoordinates, Sum.elim_inr,
      Fin.append_right]
    change _ = C₀.x i
    rw [D.coord_eq_shiftedSmallMonomial_mul_unitMonomial hu i]
    congr 1
    · refine Finset.prod_congr rfl fun j _ => ?_
      rw [← zpow_natCast, Int.toNat_of_nonneg (show 0 ≤ D.exponentOfSmall i j from (D.hpos i j).le)]
    · refine Finset.prod_congr rfl fun l _ => ?_
      rw [← zpow_natCast, Int.toNat_of_nonneg (D.shiftedUnitExponent_nonneg hu hx i l)]
  · simp [refinedCoordinates, MonomialChart.coordinates]
  · simp [refinedCoordinates, MonomialChart.coordinates, Fin.append_left]

section
variable {θ : Ω} {G : Polynomial (MvPolynomial C₀.CoordinateIndex k)} (hstd : C₀.IsStandardEtale θ G)
include hstd

theorem map_monomialSubstitution_monic : (G.map (monomialSubstitution C₀ D).toRingHom).Monic := hstd.1.map _

theorem aeval_refinedCoordinates_toRingHom_comp_monomialSubstitution : (aeval (refinedCoordinates C₀ D) : MvPolynomial _ k →ₐ[k] Ω).toRingHom.comp (monomialSubstitution C₀ D).toRingHom =
    (aeval C₀.coordinates : MvPolynomial C₀.CoordinateIndex k →ₐ[k] Ω).toRingHom := by
  rw [← aeval_refinedCoordinates_comp_monomialSubstitution C₀ D hu]; rfl

theorem eval_mapped_monomialSubstitution_eq_zero : ((G.map (monomialSubstitution C₀ D).toRingHom).map (aeval (refinedCoordinates C₀ D)).toRingHom).eval θ = 0 := by
  rw [Polynomial.map_map, aeval_refinedCoordinates_toRingHom_comp_monomialSubstitution C₀ D hu hstd]
  exact hstd.2.2.1

theorem normValuation_derivative_eval_mapped_eq_one : normValuation (Ω) ((Polynomial.derivative
    ((G.map (monomialSubstitution C₀ D).toRingHom).map (aeval (refinedCoordinates C₀ D)).toRingHom)).eval θ) = 1 := by
  rw [Polynomial.map_map, aeval_refinedCoordinates_toRingHom_comp_monomialSubstitution C₀ D hu hstd]
  exact hstd.2.2.2.1

theorem eq_adjoin_insert_refinedCoordinates (L : IntermediateField k (Ω)) (hL : L = adjoinTuple K₀ T) :
    L = adjoin k (insert θ (range (refinedCoordinates C₀ D))) := by
  subst hL
  set E := adjoin k (insert θ (range (refinedCoordinates C₀ D)))
  have hE : ∀ o, refinedCoordinates C₀ D o ∈ E := fun o => subset_adjoin k _ (Or.inr ⟨o, rfl⟩)
  have hx'' : ∀ j, D.shiftedSmallMonomial j ∈ E := fun j => hE (Sum.inl j)
  have hζ : ∀ l, D.unitMonomial l ∈ E := fun l => by
    have := hE (Sum.inr (Sum.inr (Fin.natAdd C₀.s l)))
    simpa [refinedCoordinates, Fin.append_right] using this
  have hK0 : ∀ y ∈ K₀, y ∈ adjoinTuple K₀ T := fun y hy => (le_sup_left : K₀ ≤ adjoinTuple K₀ T) hy
  have hR : ∀ y ∈ C₀.R, y ∈ K₀ := fun y hy => TranslatedPoint.mem_of_mem_localRing C₀ hy
  have huL : ∀ o, Sum.elim C₀.x T o ∈ adjoinTuple K₀ T := by
    rintro (i | m)
    · exact hK0 _ (hR _ (C₀.x_mem i).1)
    · exact (le_sup_right : adjoin k (range T) ≤ adjoinTuple K₀ T) (subset_adjoin k _ ⟨m, rfl⟩)
  apply le_antisymm
  · refine sup_le ((le_adjoin_insert_coordinates_of_isStandardEtale C₀ hstd).trans (adjoin_le_iff.2 ?_)) (adjoin_le_iff.2 ?_)
    · rintro _ (rfl | ⟨o, rfl⟩)
      · exact subset_adjoin k _ (mem_insert _ _)
      · rcases o with i | j | l
        · change C₀.x i ∈ E
          rw [D.coord_eq_shiftedSmallMonomial_mul_unitMonomial hu i]; exact prod_zpow_mul_prod_zpow_mem _ _ hx'' hζ _ _
        · have := hE (Sum.inr (Sum.inl j)); simpa [refinedCoordinates, MonomialChart.coordinates] using this
        · have := hE (Sum.inr (Sum.inr (Fin.castAdd D.c' l)))
          simpa [refinedCoordinates, MonomialChart.coordinates, Fin.append_left] using this
    · rintro _ ⟨m, rfl⟩
      rw [D.tuple_eq_shiftedSmallMonomial_mul_unitMonomial hu m]; exact prod_zpow_mul_prod_zpow_mem _ _ hx'' hζ _ _
  · refine adjoin_le_iff.2 ?_
    rintro _ (rfl | ⟨o, rfl⟩)
    · exact hK0 _ (hR _ (mem_localRing_of_isStandardEtale C₀ hstd))
    · rcases o with j | j | l
      · exact D.shiftedSmallMonomial_mem hu huL j
      · exact hK0 _ (hR _ (C₀.y_mem j).1)
      · simp only [refinedCoordinates, Sum.elim_inr]
        refine Fin.addCases (fun l => ?_) (fun l => ?_) l
        · rw [Fin.append_left]; exact hK0 _ (hR _ (C₀.W_mem l))
        · rw [Fin.append_right]; exact D.unitMonomial_mem hu huL l

end

end Desingularization.SemistableReduction.EquivariantActions.MonomialRefinement
