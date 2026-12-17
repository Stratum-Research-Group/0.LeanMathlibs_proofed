import Desingularization.LogResolution.HahnFieldEmbeddings.CenterRingMonomials
open Set MvPolynomial IntermediateField
open scoped NNReal

namespace Desingularization.LogResolution.AdditiveWords.MonomialChartExtension
open Desingularization.LogResolution.PushedBall Desingularization.HenselianFunctions Desingularization.LogResolution.LocalMonomialization

universe u

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} (C₀ : ValuationChart (normValuation Ω) K) {jT : ℕ} {T : Fin jT → Ω} (D : MonomialBasisChange C₀.x T)
  (hu : ∀ o, Sum.elim C₀.x T o ≠ 0)

noncomputable def adjoinChartSubalgebra (A : Subalgebra k Ω) {r₀ c : ℕ} {x : Fin r₀ → Ω} {T' : Fin c → Ω} (D' : MonomialBasisChange x T')
    {L : IntermediateField k Ω} (C' : ValuationChart (normValuation Ω) L) : Subalgebra k Ω :=
  Algebra.adjoin k ((A : Set Ω) ∪ range T' ∪ range C'.x ∪ range D'.unitMonomial)

include hu in
theorem shiftedSmallMonomial_eq_laurentMonomial (j : Fin D.r') :
    D.shiftedSmallMonomial j = laurentMonomial (Sum.elim C₀.x T) (D.b (Sum.inl j) + (-D.exponentShift) • ∑ l, D.b (Sum.inr l)) := by
  rw [laurentMonomial_add hu, laurentMonomial_zsmul, laurentMonomial_sum hu]
  rfl

variable {K' : IntermediateField k Ω} {C : ValuationChart (normValuation Ω) K'}
  (hCR : C.R = centerSubalgebra (normValuation Ω) (C₀.R ⊔ Algebra.adjoin k (range D.unitMonomial ∪ range D.shiftedSmallMonomial)))
  (hxy : C.HasParams D.shiftedSmallMonomial C₀.y)
  (hTpos : ∀ m j, 0 < D.b.repr (Pi.single (Sum.inr m) 1) (Sum.inl j))
  (A₂ : Subalgebra k Ω) (hC₀ : (C₀.R : Set Ω) = centerLocalization (normValuation Ω) A₂)

include hu hCR hTpos in
theorem tuple_mem_centerRing (m : Fin jT) : T m ∈ C.R := by
  have := laurentMonomial_mem_centerRing C₀ D hu hCR (Pi.single (Sum.inr m) 1) fun j => (hTpos m j).le
  rwa [laurentMonomial_single] at this

include hC₀ in
theorem subalgebra_le_base_centerRing : A₂ ≤ C₀.R := fun a ha => by
  have : a ∈ centerLocalization (normValuation Ω) A₂ := ⟨a, ha, 1, one_mem _, by simp, by simp⟩
  rw [← hC₀] at this; exact this

include hu hCR hTpos hC₀ in
theorem adjoinChartSubalgebra_le_centerRing : adjoinChartSubalgebra A₂ D C ≤ C.R := by
  refine Algebra.adjoin_le ?_
  rintro z (((hz | ⟨m, rfl⟩) | ⟨i, rfl⟩) | hz)
  · exact base_centerRing_le_centerRing C₀ D hCR (subalgebra_le_base_centerRing C₀ A₂ hC₀ hz)
  · exact tuple_mem_centerRing C₀ D hu hCR hTpos m
  · exact (C.x_mem i).1
  · obtain ⟨l, rfl⟩ := hz
    exact unitMonomial_mem_centerRing C₀ D hCR l

include hCR hxy hC₀ in
theorem centerRing_le_centerSubalgebra : C.R ≤ centerSubalgebra (normValuation Ω) (adjoinChartSubalgebra A₂ D C) := by
  have hA : A₂ ≤ adjoinChartSubalgebra A₂ D C := fun a ha =>
    Algebra.subset_adjoin (Or.inl (Or.inl (Or.inl ha)))
  have hC0 : ∀ z ∈ C₀.R, z ∈ centerSubalgebra (normValuation Ω) (adjoinChartSubalgebra A₂ D C) := fun z hz => by
    have : z ∈ centerLocalization (normValuation Ω) A₂ := by rw [← hC₀]; exact hz
    exact centerSubalgebra_mono hA this
  rw [hCR]
  refine centerSubalgebra_le_of_le_centerSubalgebra (sup_le hC0 (Algebra.adjoin_le ?_))
  rintro _ (⟨l, rfl⟩ | ⟨j, rfl⟩)
  · exact le_centerSubalgebra _ (Algebra.subset_adjoin (Or.inr ⟨l, rfl⟩))
  · obtain ⟨hr, -, hx, -⟩ := hxy
    refine le_centerSubalgebra _ (Algebra.subset_adjoin (Or.inl (Or.inr ⟨Fin.cast hr.symm j, ?_⟩)))
    rw [hx]; simp

include hu hCR hxy hTpos hC₀ in
theorem centerRing_eq_centerLocalization : (C.R : Set Ω) = centerLocalization (normValuation Ω) (adjoinChartSubalgebra A₂ D C) := by
  have h1 := centerRing_le_centerSubalgebra C₀ D hCR hxy A₂ hC₀
  have h2 : centerSubalgebra (normValuation Ω) (adjoinChartSubalgebra A₂ D C) ≤ C.R := by
    have := adjoinChartSubalgebra_le_centerRing C₀ D hu hCR hTpos A₂ hC₀
    rw [hCR] at this ⊢; exact centerSubalgebra_le_of_le_centerSubalgebra this
  rw [← coe_centerSubalgebra, le_antisymm h1 h2]

include hu hCR hxy in
theorem isMonomial_coords (o : Fin C₀.r ⊕ Fin jT) : C.IsMonomial (Sum.elim C₀.x T o) := by
  have := isMonomial_mul_laurentMonomial C₀ D hu hCR hxy 1 (one_mem _) (map_one _) (Pi.single o 1)
  rwa [one_mul, laurentMonomial_single] at this

include hu hCR hxy hTpos hC₀ in
theorem exists_monomial_denominator_laurentMonomial_coords (γ : Fin C₀.r ⊕ Fin jT → ℤ) : ∃ b ∈ A₂ ⊔ Algebra.adjoin k (range T), C.IsMonomial b ∧
    laurentMonomial (Sum.elim C₀.x T) γ * b ∈ A₂ ⊔ Algebra.adjoin k (range T) := by
  have hx : ∀ i, ∃ g ∈ A₂, ∃ h ∈ A₂, normValuation Ω h = 1 ∧ C₀.x i = g / h := fun i => by
    have : C₀.x i ∈ centerLocalization (normValuation Ω) A₂ := by rw [← hC₀]; exact (C₀.x_mem i).1
    exact this
  choose g hg h hh hh1 hxgh using hx
  have hh0 : ∀ i, h i ≠ 0 := fun i hi => by have := hh1 i; rw [hi] at this; simp at this
  have hhR : ∀ i, h i ∈ C.R := fun i => base_centerRing_le_centerRing C₀ D hCR (subalgebra_le_base_centerRing C₀ A₂ hC₀ (hh i))
  have hA2 : ∀ a ∈ A₂, a ∈ A₂ ⊔ Algebra.adjoin k (range T) := fun a ha =>
    (le_sup_left : A₂ ≤ A₂ ⊔ Algebra.adjoin k (range T)) ha
  have hTm : ∀ m, T m ∈ A₂ ⊔ Algebra.adjoin k (range T) := fun m =>
    (le_sup_right : Algebra.adjoin k (range T) ≤ A₂ ⊔ Algebra.adjoin k (range T))
      (Algebra.subset_adjoin ⟨m, rfl⟩)
  refine exists_monomial_denominator_laurentMonomial C _ (Sum.elim C₀.x T) (Sum.elim g T) (Sum.elim h 1) ?_ ?_ ?_ ?_ ?_ hu γ
  · rintro (i | m)
    · exact hA2 _ (hg i)
    · exact hTm m
  · rintro (i | m)
    · exact hA2 _ (hh i)
    · exact one_mem _
  · rintro (i | m)
    · have : g i = C₀.x i * h i := by rw [hxgh i, div_mul_cancel₀ _ (hh0 i)]
      simp only [Sum.elim_inl]; rw [this]
      exact (isMonomial_coords C₀ D hu hCR hxy (Sum.inl i)).mul (C.isMonomial_of_valuation_eq_one (hhR i) (hh1 i))
    · exact isMonomial_coords C₀ D hu hCR hxy (Sum.inr m)
  · rintro (i | m)
    · exact C.isMonomial_of_valuation_eq_one (hhR i) (hh1 i)
    · exact C.isMonomial_one
  · rintro (i | m)
    · simp only [Sum.elim_inl]; rw [hxgh i, div_mul_cancel₀ _ (hh0 i)]
    · simp

include hu hCR hxy hTpos hC₀ in
theorem hasMonomialDenominators_sup_adjoin_tuple : C.HasMonomialDenominators (A₂ ⊔ Algebra.adjoin k (range T)) := by
  refine hasMonomialDenominators_of_eq_centerLocalization C _ (adjoinChartSubalgebra A₂ D C) (centerRing_eq_centerLocalization C₀ D hu hCR hxy hTpos A₂ hC₀)
    (sup_le ((subalgebra_le_base_centerRing C₀ A₂ hC₀).trans (base_centerRing_le_centerRing C₀ D hCR))
      (Algebra.adjoin_le (by rintro _ ⟨m, rfl⟩; exact tuple_mem_centerRing C₀ D hu hCR hTpos m))) ?_
  refine exists_monomial_denominator_of_mem_adjoin C _ _ ?_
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
    exact exists_monomial_denominator_laurentMonomial_coords C₀ D hu hCR hxy hTpos A₂ hC₀ _
  · obtain ⟨l, rfl⟩ := hz
    exact exists_monomial_denominator_laurentMonomial_coords C₀ D hu hCR hxy hTpos A₂ hC₀ _

end Desingularization.LogResolution.AdditiveWords.MonomialChartExtension
