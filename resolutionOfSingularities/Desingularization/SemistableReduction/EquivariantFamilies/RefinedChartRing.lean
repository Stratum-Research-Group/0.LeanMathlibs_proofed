import Desingularization.SemistableReduction.EquivariantFamilies.LocalRingMonomials
open Set MvPolynomial IntermediateField
open scoped NNReal

namespace Desingularization.SemistableReduction.EquivariantActions.MonomialRefinement
open Desingularization.SemistableReduction.FormalFlows Desingularization.HenselianFunctions Desingularization.SemistableReduction.LocalMonomialization

universe u

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} (C₀ : MonomialChart (normValuation Ω) K) {jT : ℕ} {T : Fin jT → Ω} (D : PerronBasisData C₀.x T)
  (hu : ∀ o, Sum.elim C₀.x T o ≠ 0)

noncomputable def refinedChartRing (A : Subalgebra k Ω) {r₀ c : ℕ} {x : Fin r₀ → Ω} {T' : Fin c → Ω} (D' : PerronBasisData x T')
    {L : IntermediateField k Ω} (C' : MonomialChart (normValuation Ω) L) : Subalgebra k Ω :=
  Algebra.adjoin k ((A : Set Ω) ∪ range T' ∪ range C'.x ∪ range D'.unitMonomial)

include hu in
theorem shiftedSmallMonomial_eq_laurentMonomial (j : Fin D.r') :
    D.shiftedSmallMonomial j = laurentMonomial (Sum.elim C₀.x T) (D.b (Sum.inl j) + (-D.shiftExponent) • ∑ l, D.b (Sum.inr l)) := by
  rw [laurentMonomial_add hu, laurentMonomial_zsmul, Desingularization.SemistableReduction.Charts.MonomialDivisibility.laurentMonomial_sum hu]
  rfl

variable {K' : IntermediateField k Ω} {C : MonomialChart (normValuation Ω) K'} {θ : Ω}
  (hCR : C.R = localizationAtCenterSubalgebra (normValuation Ω) (Algebra.adjoin k (insert θ (range (refinedCoordinates C₀ D)))))
  (hxy : C.HasParameters D.shiftedSmallMonomial C₀.y)
  (hTpos : ∀ m j, 0 < D.b.repr (Pi.single (Sum.inr m) 1) (Sum.inl j))
  {G : Polynomial (MvPolynomial C₀.CoordinateIndex k)} (hstd : C₀.IsStandardEtale θ G)
  (A₂ : Subalgebra k Ω) (hC₀ : (C₀.R : Set Ω) = localizationSetAtCenter (normValuation Ω) A₂)

include hu hCR hTpos in
theorem tuple_mem_localRing (m : Fin jT) : T m ∈ C.R := by
  have := laurentMonomial_mem_localRing_of_basis_repr_nonneg C₀ D hu hCR (Pi.single (Sum.inr m) 1) fun j => (hTpos m j).le
  rwa [laurentMonomial_single] at this

include hC₀ in
theorem baseRing_le_localRing : A₂ ≤ C₀.R := fun a ha => by
  have : a ∈ localizationSetAtCenter (normValuation Ω) A₂ := ⟨a, ha, 1, one_mem _, by simp, by simp⟩
  rw [← hC₀] at this; exact this

include hu hCR hTpos hstd hC₀ in
theorem refinedChartRing_le_localRing : refinedChartRing A₂ D C ≤ C.R := by
  refine Algebra.adjoin_le ?_
  rintro z (((hz | ⟨m, rfl⟩) | ⟨i, rfl⟩) | hz)
  · exact localRing_le_of_isStandardEtale C₀ D hu hCR hstd (baseRing_le_localRing C₀ A₂ hC₀ hz)
  · exact tuple_mem_localRing C₀ D hu hCR hTpos m
  · exact (C.x_mem i).1
  · obtain ⟨l, rfl⟩ := hz
    exact unitMonomial_mem_localRing C₀ D hCR l

include hCR hxy hstd hC₀ in
theorem localRing_le_centerSubalgebra_refinedChartRing : C.R ≤ localizationAtCenterSubalgebra (normValuation Ω) (refinedChartRing A₂ D C) := by
  have hA : A₂ ≤ refinedChartRing A₂ D C := fun a ha =>
    Algebra.subset_adjoin (Or.inl (Or.inl (Or.inl ha)))
  have hC0 : ∀ z ∈ C₀.R, z ∈ localizationAtCenterSubalgebra (normValuation Ω) (refinedChartRing A₂ D C) := fun z hz => by
    have : z ∈ localizationSetAtCenter (normValuation Ω) A₂ := by rw [← hC₀]; exact hz
    exact localizationAtCenterSubalgebra_mono hA this
  rw [hCR]
  refine localizationAtCenterSubalgebra_le_of_le (Algebra.adjoin_le ?_)
  rintro _ (rfl | ⟨o, rfl⟩)
  · exact hC0 _ (mem_localRing_of_isStandardEtale C₀ hstd)
  · rcases o with j | j | l
    · obtain ⟨hr, -, hx, -⟩ := hxy
      refine le_localizationAtCenterSubalgebra _ (Algebra.subset_adjoin (Or.inl (Or.inr ⟨Fin.cast hr.symm j, ?_⟩)))
      rw [hx]; simp [refinedCoordinates]
    · simpa [refinedCoordinates] using hC0 _ (C₀.y_mem j).1
    · simp only [refinedCoordinates, Sum.elim_inr]
      refine Fin.addCases (fun l => ?_) (fun l => ?_) l
      · rw [Fin.append_left]; exact hC0 _ (C₀.W_mem l)
      · rw [Fin.append_right]
        exact le_localizationAtCenterSubalgebra _ (Algebra.subset_adjoin (Or.inr ⟨l, rfl⟩))

include hu hCR hxy hTpos hstd hC₀ in
theorem localRing_eq_localizationAtCenter_refinedChartRing : (C.R : Set Ω) = localizationSetAtCenter (normValuation Ω) (refinedChartRing A₂ D C) := by
  have h1 := localRing_le_centerSubalgebra_refinedChartRing C₀ D hCR hxy hstd A₂ hC₀
  have h2 : localizationAtCenterSubalgebra (normValuation Ω) (refinedChartRing A₂ D C) ≤ C.R := by
    have := refinedChartRing_le_localRing C₀ D hu hCR hTpos hstd A₂ hC₀
    rw [hCR] at this ⊢; exact localizationAtCenterSubalgebra_le_of_le this
  rw [← coe_localizationAtCenterSubalgebra, le_antisymm h1 h2]

include hu hCR hxy in
theorem isMonomial_sumElim_coordinates (o : Fin C₀.r ⊕ Fin jT) : C.IsMonomial (Sum.elim C₀.x T o) := by
  have := isMonomial_mul_laurentMonomial C₀ D hu hCR hxy 1 (one_mem _) (map_one _) (Pi.single o 1)
  rwa [one_mul, laurentMonomial_single] at this

include hu hCR hxy hTpos hstd hC₀ in
theorem exists_isMonomial_mul_laurentMonomial_mem (γ : Fin C₀.r ⊕ Fin jT → ℤ) : ∃ b ∈ A₂ ⊔ Algebra.adjoin k (range T), C.IsMonomial b ∧
    laurentMonomial (Sum.elim C₀.x T) γ * b ∈ A₂ ⊔ Algebra.adjoin k (range T) := by
  have hx : ∀ i, ∃ g ∈ A₂, ∃ h ∈ A₂, normValuation Ω h = 1 ∧ C₀.x i = g / h := fun i => by
    have : C₀.x i ∈ localizationSetAtCenter (normValuation Ω) A₂ := by rw [← hC₀]; exact (C₀.x_mem i).1
    exact this
  choose g hg h hh hh1 hxgh using hx
  have hh0 : ∀ i, h i ≠ 0 := fun i hi => by have := hh1 i; rw [hi] at this; simp at this
  have hhR : ∀ i, h i ∈ C.R := fun i => localRing_le_of_isStandardEtale C₀ D hu hCR hstd (baseRing_le_localRing C₀ A₂ hC₀ (hh i))
  have hA2 : ∀ a ∈ A₂, a ∈ A₂ ⊔ Algebra.adjoin k (range T) := fun a ha =>
    (le_sup_left : A₂ ≤ A₂ ⊔ Algebra.adjoin k (range T)) ha
  have hTm : ∀ m, T m ∈ A₂ ⊔ Algebra.adjoin k (range T) := fun m =>
    (le_sup_right : Algebra.adjoin k (range T) ≤ A₂ ⊔ Algebra.adjoin k (range T))
      (Algebra.subset_adjoin ⟨m, rfl⟩)
  refine exists_isMonomial_mul_laurentMonomial_mem_of_mul_eq C _ (Sum.elim C₀.x T) (Sum.elim g T) (Sum.elim h 1) ?_ ?_ ?_ ?_ ?_ hu γ
  · rintro (i | m)
    · exact hA2 _ (hg i)
    · exact hTm m
  · rintro (i | m)
    · exact hA2 _ (hh i)
    · exact one_mem _
  · rintro (i | m)
    · have : g i = C₀.x i * h i := by rw [hxgh i, div_mul_cancel₀ _ (hh0 i)]
      simp only [Sum.elim_inl]; rw [this]
      exact (isMonomial_sumElim_coordinates C₀ D hu hCR hxy (Sum.inl i)).mul (C.isMonomial_of_valuation_eq_one (hhR i) (hh1 i))
    · exact isMonomial_sumElim_coordinates C₀ D hu hCR hxy (Sum.inr m)
  · rintro (i | m)
    · exact C.isMonomial_of_valuation_eq_one (hhR i) (hh1 i)
    · exact C.isMonomial_one
  · rintro (i | m)
    · simp only [Sum.elim_inl]; rw [hxgh i, div_mul_cancel₀ _ (hh0 i)]
    · simp

include hu hCR hxy hTpos hstd hC₀ in
theorem hasMonomialDenominatorsOver_sup_adjoin_tuple : C.HasMonomialDenominatorsOver (A₂ ⊔ Algebra.adjoin k (range T)) := by
  refine hasMonomialDenominatorsOver_of_eq_localizationAtCenter C _ (refinedChartRing A₂ D C) (localRing_eq_localizationAtCenter_refinedChartRing C₀ D hu hCR hxy hTpos hstd A₂ hC₀)
    (sup_le ((baseRing_le_localRing C₀ A₂ hC₀).trans (localRing_le_of_isStandardEtale C₀ D hu hCR hstd))
      (Algebra.adjoin_le (by rintro _ ⟨m, rfl⟩; exact tuple_mem_localRing C₀ D hu hCR hTpos m))) ?_
  refine exists_isMonomial_mul_mem_of_mem_adjoin C _ _ ?_
  have hA2 : ∀ a ∈ A₂, a ∈ A₂ ⊔ Algebra.adjoin k (range T) := fun a ha =>
    (le_sup_left : A₂ ≤ A₂ ⊔ Algebra.adjoin k (range T)) ha
  rintro z (((hz | ⟨m, rfl⟩) | ⟨i, rfl⟩) | hz)
  · exact ⟨1, one_mem _, C.isMonomial_one, by rw [mul_one]; exact hA2 z hz⟩
  · exact ⟨1, one_mem _, C.isMonomial_one, by
      rw [mul_one]; exact (le_sup_right : Algebra.adjoin k (range T) ≤ A₂ ⊔ Algebra.adjoin k (range T))
        (Algebra.subset_adjoin ⟨m, rfl⟩)⟩
  · have hxy' := hxy
    obtain ⟨hr, -, hx, -⟩ := hxy'
    rw [hx, shiftedSmallMonomial_eq_laurentMonomial C₀ D hu]
    exact exists_isMonomial_mul_laurentMonomial_mem C₀ D hu hCR hxy hTpos hstd A₂ hC₀ _
  · obtain ⟨l, rfl⟩ := hz
    exact exists_isMonomial_mul_laurentMonomial_mem C₀ D hu hCR hxy hTpos hstd A₂ hC₀ _

end Desingularization.SemistableReduction.EquivariantActions.MonomialRefinement
