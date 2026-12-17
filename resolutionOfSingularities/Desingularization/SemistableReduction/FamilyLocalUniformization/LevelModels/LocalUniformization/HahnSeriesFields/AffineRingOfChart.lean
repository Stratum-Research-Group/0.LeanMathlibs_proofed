import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.LocalUniformization.HahnSeriesFields.RefinedChartRingMembership
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.ValuationCharts.ImmediateExtensions
noncomputable section

open Set IntermediateField
open scoped NNReal

namespace Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.MonomialRefinement
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization

universe u

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} (C₀ : Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.ValuationChart (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) K) {jT : ℕ} {T : Fin jT → Ω} (D : Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.MonomialRefinement.MonomialBasisChange k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) C₀.x T)
  (hu : ∀ o, Sum.elim C₀.x T o ≠ 0)

noncomputable def affineRingOfChart (A : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) Ω) {r₀ c : ℕ} {x : Fin r₀ → Ω} {T' : Fin c → Ω}
    (D' : Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.MonomialRefinement.MonomialBasisChange k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) x T') {L : IntermediateField k Ω} (C' : Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.ValuationChart (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) L) : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) Ω :=
  Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) ((A : Set Ω) ∪ range T' ∪ insert C'.x0 (range C'.x) ∪ range D'.unitVar)

include hu in
theorem complementaryVar_eq_algebraMap_mul_laurentMonomial : D.complementaryVar = algebraMap k Ω (D.π' * (∏ j, D.sc j)⁻¹) *
    Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.laurentMonomial (Sum.elim C₀.x T) (-(∑ j, D.b (Sum.inl j))) := by
  have h1 : ∏ j, D.boundaryVar j = algebraMap k Ω (∏ j, D.sc j) * Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.laurentMonomial (Sum.elim C₀.x T) (∑ j, D.b (Sum.inl j)) := by
    rw [Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.ValueMapKernels.laurentMonomial_sum hu, map_prod, ← Finset.prod_mul_distrib]
    rfl
  rw [Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.MonomialRefinement.MonomialBasisChange.complementaryVar, h1, Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.laurentMonomial_neg, map_mul, map_inv₀, div_eq_mul_inv, mul_inv, mul_assoc]

theorem refinedPi_mul_inv_prod_boundaryConst_ne_zero : D.π' * (∏ j, D.sc j)⁻¹ ≠ 0 :=
  mul_ne_zero D.hπ' (inv_ne_zero (Finset.prod_ne_zero_iff.2 fun j _ => D.hsc j))

variable {K' : IntermediateField k Ω} {C : Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.ValuationChart (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) K'} {θN : Ω}
  (hCR : C.R = Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.localizationAtCenterSubalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) (Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) (insert θN (insert D.complementaryVar (range (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.MonomialRefinement.refinedCoordinates C₀ D))))))
  (hxy : C.HasParameters D.boundaryVar C₀.y) (hpi : C.HasPiAndComplementaryParameter D.π' D.complementaryVar) (hF : Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.MonomialRefinement.IsFullCoordinatesAndVariables C₀ D)
  {θ : Ω} {G : Polynomial Ω} (hstd : C₀.IsStandardEtalePresentation θ G) {N : ℕ} (hθ : θN = D.prodUnitVars ^ N * θ)
  (A₂ : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) Ω) (hC₀ : (C₀.R : Set Ω) = Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.localizationAtCenter (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) A₂)

include hC₀ in
theorem subalgebra_le_ring : A₂ ≤ C₀.R := fun a ha => by
  have : a ∈ Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.localizationAtCenter (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) A₂ := ⟨a, ha, 1, one_mem _, by simp, by simp⟩
  rw [← hC₀] at this; exact this

include hCR hF hstd hθ hC₀ in
theorem affineRingOfChart_le_ring : Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.MonomialRefinement.affineRingOfChart A₂ D C ≤ C.R := by
  refine Algebra.adjoin_le ?_
  rintro z (((hz | ⟨m, rfl⟩) | (rfl | ⟨i, rfl⟩)) | hz)
  · exact Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.MonomialRefinement.ring_le_of_isFullCoordinatesAndVariables C₀ D hCR hF hstd hθ (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.MonomialRefinement.subalgebra_le_ring C₀ A₂ hC₀ hz)
  · exact Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.MonomialRefinement.param_mem_ring_of_isFullCoordinatesAndVariables C₀ D hCR hF m
  · exact C.x0_mem.1
  · exact (C.x_mem i).1
  · obtain ⟨l, rfl⟩ := hz
    exact Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.MonomialRefinement.unitVar_mem_ring C₀ D hCR l

include hCR hxy hpi hstd hθ hC₀ in
theorem ring_le_centerSubalgebra_affineRingOfChart : C.R ≤ Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.localizationAtCenterSubalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.MonomialRefinement.affineRingOfChart A₂ D C) := by
  have hA : A₂ ≤ Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.MonomialRefinement.affineRingOfChart A₂ D C := fun a ha =>
    Algebra.subset_adjoin (Or.inl (Or.inl (Or.inl ha)))
  have hC0 : ∀ z ∈ C₀.R, z ∈ Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.localizationAtCenterSubalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.MonomialRefinement.affineRingOfChart A₂ D C) := fun z hz => by
    have : z ∈ Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.localizationAtCenter (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) A₂ := by rw [← hC₀]; exact hz
    exact Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.centerSubalgebra_mono hA this
  have hζ : ∀ l, D.unitVar l ∈ Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.MonomialRefinement.affineRingOfChart A₂ D C := fun l => Algebra.subset_adjoin (Or.inr ⟨l, rfl⟩)
  rw [hCR]
  refine Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.centerSubalgebra_le_centerSubalgebra (Algebra.adjoin_le ?_)
  rintro _ (rfl | rfl | ⟨o, rfl⟩)
  · rw [hθ]
    exact mul_mem (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.le_centerSubalgebra _ (pow_mem (prod_mem fun l _ => hζ l) _)) (hC0 _ (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.MonomialRefinement.mem_ring_of_isStandardEtalePresentation C₀ hstd))
  · refine Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.le_centerSubalgebra _ (Algebra.subset_adjoin (Or.inl (Or.inr (Or.inl ?_))))
    exact hpi.2.symm
  · rcases o with j | j | l
    · obtain ⟨hr, -, hx, -⟩ := hxy
      refine Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.le_centerSubalgebra _ (Algebra.subset_adjoin (Or.inl (Or.inr (Or.inr ⟨Fin.cast hr.symm j, ?_⟩))))
      rw [hx]; simp [Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.MonomialRefinement.refinedCoordinates]
    · simpa [Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.MonomialRefinement.refinedCoordinates] using hC0 _ (C₀.y_mem j).1
    · simp only [Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.MonomialRefinement.refinedCoordinates, Sum.elim_inr]
      refine Fin.addCases (fun l => ?_) (fun l => ?_) l
      · rw [Fin.append_left]; exact hC0 _ (C₀.W_mem l)
      · rw [Fin.append_right]
        exact Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.le_centerSubalgebra _ (hζ l)

include hCR hxy hpi hF hstd hθ hC₀ in
theorem ring_eq_localizationAtCenter_affineRingOfChart : (C.R : Set Ω) = Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.localizationAtCenter (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.MonomialRefinement.affineRingOfChart A₂ D C) := by
  have h1 := Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.MonomialRefinement.ring_le_centerSubalgebra_affineRingOfChart C₀ D hCR hxy hpi hstd hθ A₂ hC₀
  have h2 : Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.localizationAtCenterSubalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.MonomialRefinement.affineRingOfChart A₂ D C) ≤ C.R := by
    have := Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.MonomialRefinement.affineRingOfChart_le_ring C₀ D hCR hF hstd hθ A₂ hC₀
    rw [hCR] at this ⊢; exact Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.centerSubalgebra_le_centerSubalgebra this
  rw [← Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.coe_centerSubalgebra, le_antisymm h1 h2]

include hCR hxy in
theorem isMonomial_sumElim_boundaryCoord_param (o : Fin C₀.r ⊕ Fin jT) : C.IsMonomial (Sum.elim C₀.x T o) := by
  classical
  have := Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.MonomialRefinement.isMonomial_mul_laurentMonomial C₀ D hCR hxy 1 (one_mem _) (map_one _) (Pi.single o 1)
  rwa [one_mul, Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.laurentMonomial_single] at this

include hu hCR hxy hF hstd hθ hC₀ in
theorem exists_monomial_denominator_sup_adjoin_params {γ : k} (hγ : γ ≠ 0) (a : Fin C₀.r ⊕ Fin jT → ℤ) :
    ∃ b ∈ A₂ ⊔ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) (range T), C.IsMonomial b ∧
    algebraMap k Ω γ * Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.laurentMonomial (Sum.elim C₀.x T) a * b ∈ A₂ ⊔ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) (range T) := by
  have hx : ∀ i, ∃ g ∈ A₂, ∃ h ∈ A₂, Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω h = 1 ∧ C₀.x i = g / h := fun i => by
    have : C₀.x i ∈ Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.localizationAtCenter (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) A₂ := by rw [← hC₀]; exact (C₀.x_mem i).1
    exact this
  choose g hg h hh hh1 hxgh using hx
  have hh0 : ∀ i, h i ≠ 0 := fun i hi => by have := hh1 i; rw [hi] at this; simp at this
  have hhR : ∀ i, h i ∈ C.R := fun i => Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.MonomialRefinement.ring_le_of_isFullCoordinatesAndVariables C₀ D hCR hF hstd hθ (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.MonomialRefinement.subalgebra_le_ring C₀ A₂ hC₀ (hh i))
  have hA2 : ∀ a ∈ A₂, a ∈ A₂ ⊔ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) (range T) := fun a ha =>
    (le_sup_left : A₂ ≤ A₂ ⊔ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) (range T)) ha
  have hTm : ∀ m, T m ∈ A₂ ⊔ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) (range T) := fun m =>
    (le_sup_right : Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) (range T) ≤ A₂ ⊔ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) (range T))
      (Algebra.subset_adjoin ⟨m, rfl⟩)
  refine Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.MonomialRefinement.exists_monomial_denominator_const_mul_laurentMonomial C _ (Sum.elim C₀.x T) (Sum.elim g T) (Sum.elim h 1) ?_ ?_ ?_ ?_ ?_ hu hγ a
  · rintro (i | m)
    · exact hA2 _ (hg i)
    · exact hTm m
  · rintro (i | m)
    · exact hA2 _ (hh i)
    · exact one_mem _
  · rintro (i | m)
    · have : g i = C₀.x i * h i := by rw [hxgh i, div_mul_cancel₀ _ (hh0 i)]
      simp only [Sum.elim_inl]; rw [this]
      exact (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.MonomialRefinement.isMonomial_sumElim_boundaryCoord_param C₀ D hCR hxy (Sum.inl i)).mul (C.isMonomial_of_valuation_eq_one (hhR i) (hh1 i))
    · exact Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.MonomialRefinement.isMonomial_sumElim_boundaryCoord_param C₀ D hCR hxy (Sum.inr m)
  · rintro (i | m)
    · exact C.isMonomial_of_valuation_eq_one (hhR i) (hh1 i)
    · exact C.isMonomial_one
  · rintro (i | m)
    · simp only [Sum.elim_inl]; rw [hxgh i, div_mul_cancel₀ _ (hh0 i)]
    · simp

include hu hCR hxy hpi hF hstd hθ hC₀ in
theorem hasMonomialDenominatorsOver_sup_adjoin_params : C.HasMonomialDenominatorsOver (A₂ ⊔ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) (range T)) := by
  refine Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.MonomialRefinement.hasMonomialDenominatorsOver_of_localizationAtCenter C _ (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.MonomialRefinement.affineRingOfChart A₂ D C) (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.MonomialRefinement.ring_eq_localizationAtCenter_affineRingOfChart C₀ D hCR hxy hpi hF hstd hθ A₂ hC₀)
    (sup_le ((Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.MonomialRefinement.subalgebra_le_ring C₀ A₂ hC₀).trans (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.MonomialRefinement.ring_le_of_isFullCoordinatesAndVariables C₀ D hCR hF hstd hθ))
      (Algebra.adjoin_le (by rintro _ ⟨m, rfl⟩; exact Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.MonomialRefinement.param_mem_ring_of_isFullCoordinatesAndVariables C₀ D hCR hF m))) ?_
  refine Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.MonomialRefinement.exists_monomial_denominator_of_mem_adjoin C _ _ ?_
  have hA2 : ∀ a ∈ A₂, a ∈ A₂ ⊔ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) (range T) := fun a ha =>
    (le_sup_left : A₂ ≤ A₂ ⊔ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) (range T)) ha
  rintro z (((hz | ⟨m, rfl⟩) | (rfl | ⟨i, rfl⟩)) | hz)
  · exact ⟨1, one_mem _, C.isMonomial_one, by rw [mul_one]; exact hA2 z hz⟩
  · exact ⟨1, one_mem _, C.isMonomial_one, by
      rw [mul_one]; exact (le_sup_right : Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) (range T) ≤ A₂ ⊔ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) (range T))
        (Algebra.subset_adjoin ⟨m, rfl⟩)⟩
  · rw [hpi.2, Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.MonomialRefinement.complementaryVar_eq_algebraMap_mul_laurentMonomial C₀ D hu]
    exact Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.MonomialRefinement.exists_monomial_denominator_sup_adjoin_params C₀ D hu hCR hxy hF hstd hθ A₂ hC₀ (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.MonomialRefinement.refinedPi_mul_inv_prod_boundaryConst_ne_zero C₀ D) _
  · have hxy' := hxy
    obtain ⟨hr, -, hx, -⟩ := hxy'
    rw [hx]
    exact Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.MonomialRefinement.exists_monomial_denominator_sup_adjoin_params C₀ D hu hCR hxy hF hstd hθ A₂ hC₀ (D.hsc _) _
  · obtain ⟨l, rfl⟩ := hz
    exact Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.MonomialRefinement.exists_monomial_denominator_sup_adjoin_params C₀ D hu hCR hxy hF hstd hθ A₂ hC₀ (D.hsz l) _

end Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.MonomialRefinement
