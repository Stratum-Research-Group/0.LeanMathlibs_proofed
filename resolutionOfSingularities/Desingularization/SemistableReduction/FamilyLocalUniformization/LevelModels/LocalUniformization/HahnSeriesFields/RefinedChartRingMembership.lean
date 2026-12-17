import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.LocalUniformization.HahnSeriesFields.MonomialDenominators
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.ValuationCharts.ImmediateExtensions
noncomputable section

open Set IntermediateField
open scoped NNReal

namespace Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.MonomialRefinement
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization

universe u

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} (C₀ : Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.ValuationChart (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) K) {jT : ℕ} {T : Fin jT → Ω} (D : Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.MonomialRefinement.MonomialBasisChange k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) C₀.x T)
  {K' : IntermediateField k Ω} {C : Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.ValuationChart (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) K'} {θN : Ω}
  (hCR : C.R = Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.localizationAtCenterSubalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) (Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) (insert θN (insert D.complementaryVar (range (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.MonomialRefinement.refinedCoordinates C₀ D))))))

theorem algebraMap_mem_ring_of_valuation_le_one {γ : k} (h : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω (algebraMap k Ω γ) ≤ 1) : algebraMap k Ω γ ∈ C.R :=
  C.R.algebraMap_mem (⟨γ, h⟩ : Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω))

theorem mem_ring_of_isGroundMaximalIdealMultiple {ψ : Ω} (h : C.IsGroundMaximalIdealMultiple ψ) : ψ ∈ C.R := by
  obtain ⟨ϖ, hϖ, g, hg, rfl⟩ := h
  exact mul_mem (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.MonomialRefinement.algebraMap_mem_ring_of_valuation_le_one hϖ.le) hg

theorem zpow_mem_ring_of_inv_mem {z : Ω} (hz : z ∈ C.R) (hz' : z⁻¹ ∈ C.R) (n : ℤ) : z ^ n ∈ C.R := by
  obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg n
  · rw [zpow_natCast]; exact pow_mem hz _
  · rw [zpow_neg, zpow_natCast, ← inv_pow]; exact pow_mem hz' _

section
include hCR

theorem refinedCoordinates_mem_ring (o) : Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.MonomialRefinement.refinedCoordinates C₀ D o ∈ C.R := by
  rw [hCR]; exact Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.le_centerSubalgebra _ (Algebra.subset_adjoin (mem_insert_of_mem _ (mem_insert_of_mem _ ⟨o, rfl⟩)))

theorem scaledRoot_mem_ring : θN ∈ C.R := by
  rw [hCR]; exact Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.le_centerSubalgebra _ (Algebra.subset_adjoin (mem_insert _ _))

theorem complementaryVar_mem_ring : D.complementaryVar ∈ C.R := by
  rw [hCR]; exact Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.le_centerSubalgebra _ (Algebra.subset_adjoin (mem_insert_of_mem _ (mem_insert _ _)))

theorem refinedBaseRing_le_ring : Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.MonomialRefinement.refinedBaseRing C₀ D ≤ C.R := by
  refine Algebra.adjoin_le ?_
  rintro _ (rfl | ⟨o, rfl⟩)
  · exact Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.MonomialRefinement.complementaryVar_mem_ring C₀ D hCR
  · exact Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.MonomialRefinement.refinedCoordinates_mem_ring C₀ D hCR o

theorem unitVar_mem_ring (l : Fin D.c') : D.unitVar l ∈ C.R := Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.MonomialRefinement.refinedBaseRing_le_ring C₀ D hCR (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.MonomialRefinement.unitVar_mem_refinedBaseRing C₀ D l)

theorem modelSubalgebra_le_ring : Desingularization.SemistableReduction.TerminalPresentations.ChartDescent.modelSubalgebra (k := k) (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) D.complementaryVar D.boundaryVar ≤ C.R := (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.MonomialRefinement.modelSubalgebra_le_refinedBaseRing C₀ D).trans (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.MonomialRefinement.refinedBaseRing_le_ring C₀ D hCR)

theorem unitVar_inv_mem_ring (l : Fin D.c') : (D.unitVar l)⁻¹ ∈ C.R := C.inv_mem_of_valuation_eq_one (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.MonomialRefinement.unitVar_mem_ring C₀ D hCR l) (D.valuation_unitVar l)

theorem laurentMonomial_unitVar_mem_ring (β : Fin D.c' → ℤ) : Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.laurentMonomial D.unitVar β ∈ C.R :=
  prod_mem fun l _ => Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.MonomialRefinement.zpow_mem_ring_of_inv_mem (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.MonomialRefinement.unitVar_mem_ring C₀ D hCR l) (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.MonomialRefinement.unitVar_inv_mem_ring C₀ D hCR l) _

theorem prodUnitVars_mem_ring : D.prodUnitVars ∈ C.R := prod_mem fun l _ => Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.MonomialRefinement.unitVar_mem_ring C₀ D hCR l

theorem isGroundMaximalIdealMultiple_mul_of_isUniformizerMultiple {γ : k} {a : Fin C₀.r ⊕ Fin jT → ℤ} (h : D.IsUniformizerMultiple γ a) {e : Ω} (he : e ∈ C.R) :
    C.IsGroundMaximalIdealMultiple (e * (algebraMap k Ω γ * Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.laurentMonomial (Sum.elim C₀.x T) a)) := by
  obtain ⟨g, hg, eq⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.MonomialRefinement.exists_eq_varpi_mul_laurentMonomial_unitVar C₀ D h
  exact ⟨D.ϖ, D.hϖ1, e * (g * Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.laurentMonomial D.unitVar (D.unitExponents a)),
    mul_mem he (mul_mem (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.MonomialRefinement.modelSubalgebra_le_ring C₀ D hCR hg) (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.MonomialRefinement.laurentMonomial_unitVar_mem_ring C₀ D hCR _)), by rw [eq]; ring⟩

theorem isGroundMaximalIdealMultiple_mul_laurentMonomial_of_one {a : Fin C₀.r ⊕ Fin jT → ℤ} (h : D.IsUniformizerMultiple 1 a) {e : Ω} (he : e ∈ C.R) :
    C.IsGroundMaximalIdealMultiple (e * Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.laurentMonomial (Sum.elim C₀.x T) a) := by
  have := Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.MonomialRefinement.isGroundMaximalIdealMultiple_mul_of_isUniformizerMultiple C₀ D hCR h he
  rwa [map_one, one_mul] at this

theorem boundaryCoord_mem_ring_of_isFullCoordinatesAndVariables (hF : Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.MonomialRefinement.IsFullCoordinatesAndVariables C₀ D) (i : Fin C₀.r) : C₀.x i ∈ C.R := by
  classical
  have := Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.MonomialRefinement.mem_ring_of_isGroundMaximalIdealMultiple (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.MonomialRefinement.isGroundMaximalIdealMultiple_mul_laurentMonomial_of_one C₀ D hCR (hF.x i) (one_mem _))
  rwa [one_mul, Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.laurentMonomial_single] at this

theorem param_mem_ring_of_isFullCoordinatesAndVariables (hF : Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.MonomialRefinement.IsFullCoordinatesAndVariables C₀ D) (m : Fin jT) : T m ∈ C.R := by
  classical
  have := Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.MonomialRefinement.mem_ring_of_isGroundMaximalIdealMultiple (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.MonomialRefinement.isGroundMaximalIdealMultiple_mul_laurentMonomial_of_one C₀ D hCR (hF.T m) (one_mem _))
  rwa [one_mul, Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.laurentMonomial_single] at this

theorem complementCoord_mem_ring_of_isFullCoordinatesAndVariables (hF : Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.MonomialRefinement.IsFullCoordinatesAndVariables C₀ D) : C₀.x0 ∈ C.R := by
  have := Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.MonomialRefinement.mem_ring_of_isGroundMaximalIdealMultiple (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.MonomialRefinement.isGroundMaximalIdealMultiple_mul_of_isUniformizerMultiple C₀ D hCR hF.x0 (one_mem _))
  rwa [one_mul, ← Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.MonomialRefinement.complementCoord_eq_pi_mul_laurentMonomial C₀ T] at this

variable (hxy : C.HasParameters D.boundaryVar C₀.y)
include hxy

theorem exists_boundaryVar_eq_boundaryCoord (j : Fin D.r') : ∃ i, D.boundaryVar j = C.x i := by
  obtain ⟨hr, -, hx, -⟩ := hxy
  exact ⟨Fin.cast hr.symm j, by rw [hx]; simp⟩

theorem isMonomial_boundaryVar (j : Fin D.r') : C.IsMonomial (D.boundaryVar j) := by
  obtain ⟨i, hi⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.MonomialRefinement.exists_boundaryVar_eq_boundaryCoord C₀ D hCR hxy j
  rw [hi]; exact C.isMonomial_boundaryCoord i

theorem isMonomial_mul_laurentMonomial (e : Ω) (he : e ∈ C.R) (he1 : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω e = 1) (a : Fin C₀.r ⊕ Fin jT → ℤ) :
    C.IsMonomial (e * Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.laurentMonomial (Sum.elim C₀.x T) a) := by
  rw [D.laurentMonomial_eq a]
  refine (C.isMonomial_of_valuation_eq_one he he1).mul (((C.isMonomial_algebraMap (D.monomialConstant_ne_zero a)).mul ?_).mul
    (C.isMonomial_of_valuation_eq_one (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.MonomialRefinement.laurentMonomial_unitVar_mem_ring C₀ D hCR _) (D.valuation_laurentMonomial_unitVar _)))
  exact Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.ValuationChart.IsMonomial.prod _ fun j _ => (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.MonomialRefinement.isMonomial_boundaryVar C₀ D hCR hxy j).zpow _

theorem isAdaptedMonomial_mul_const_laurentMonomial (e : Ω) (he : e ∈ C.R) (he1 : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω e = 1) {γ : k} (hγ : γ ≠ 0) (a : Fin C₀.r ⊕ Fin jT → ℤ)
    (hS : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω (algebraMap k Ω γ * Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.laurentMonomial (Sum.elim C₀.x T) a) < 1 → D.IsUniformizerMultiple γ a) :
    C.IsAdaptedMonomial (e * (algebraMap k Ω γ * Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.laurentMonomial (Sum.elim C₀.x T) a)) := by
  have hw : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω (e * (algebraMap k Ω γ * Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.laurentMonomial (Sum.elim C₀.x T) a)) = Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω (algebraMap k Ω γ * Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.laurentMonomial (Sum.elim C₀.x T) a) := by
    rw [map_mul, he1, one_mul]
  have hγ0 : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω (algebraMap k Ω γ) ≠ 0 := (Valuation.ne_zero_iff _).2 ((_root_.map_ne_zero _).2 hγ)
  refine ⟨?_, fun h1 => ?_, fun h1 => ?_⟩
  · rw [mul_left_comm]
    exact (C.isMonomial_algebraMap hγ).mul (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.MonomialRefinement.isMonomial_mul_laurentMonomial C₀ D hCR hxy e he he1 a)
  · rw [hw] at h1
    rcases h1.lt_or_eq with h | h
    · exact Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.MonomialRefinement.mem_ring_of_isGroundMaximalIdealMultiple (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.MonomialRefinement.isGroundMaximalIdealMultiple_mul_of_isUniformizerMultiple C₀ D hCR (hS h) he)
    · have h0 : D.boundaryExponents a = 0 := D.boundaryExponents_eq_zero ⟨γ⁻¹, inv_ne_zero hγ, by
        rw [map_mul] at h
        rw [map_inv₀, map_inv₀]; exact eq_inv_of_mul_eq_one_right h⟩
      have h2 : Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.laurentMonomial D.boundaryVar (D.boundaryExponents a) = 1 := by rw [h0]; simp [Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.laurentMonomial]
      have h3 := D.laurentMonomial_eq a
      rw [h2, mul_one] at h3
      have h4 : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω (algebraMap k Ω (γ * D.monomialConstant a)) = 1 := by
        rw [h3, ← mul_assoc, map_mul, D.valuation_laurentMonomial_unitVar, mul_one, ← map_mul] at h; exact h
      have e2 : e * (algebraMap k Ω γ * (algebraMap k Ω (D.monomialConstant a) * Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.laurentMonomial D.unitVar (D.unitExponents a))) =
          e * (algebraMap k Ω (γ * D.monomialConstant a) * Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.laurentMonomial D.unitVar (D.unitExponents a)) := by rw [map_mul]; ring
      rw [h3, e2]
      exact mul_mem he (mul_mem (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.MonomialRefinement.algebraMap_mem_ring_of_valuation_le_one h4.le) (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.MonomialRefinement.laurentMonomial_unitVar_mem_ring C₀ D hCR _))
  · rw [hw] at h1
    exact Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.MonomialRefinement.isGroundMaximalIdealMultiple_mul_of_isUniformizerMultiple C₀ D hCR (hS h1) he

end

include hCR in
theorem ring_le_of_isFullCoordinatesAndVariables (hF : Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.MonomialRefinement.IsFullCoordinatesAndVariables C₀ D) {θ : Ω} {G : Polynomial Ω} (hstd : C₀.IsStandardEtalePresentation θ G) {N : ℕ}
    (hθ : θN = D.prodUnitVars ^ N * θ) : C₀.R ≤ C.R := by
  have hle : C₀.baseAlgebra ⊔ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) {θ} ≤ C.R := by
    refine sup_le (Algebra.adjoin_le ?_) (Algebra.adjoin_le ?_)
    · rintro _ (rfl | ⟨o, rfl⟩)
      · exact Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.MonomialRefinement.complementCoord_mem_ring_of_isFullCoordinatesAndVariables C₀ D hCR hF
      · rcases o with i | j | l
        · exact Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.MonomialRefinement.boundaryCoord_mem_ring_of_isFullCoordinatesAndVariables C₀ D hCR hF i
        · exact Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.MonomialRefinement.refinedBaseRing_le_ring C₀ D hCR (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.MonomialRefinement.interiorCoord_mem_refinedBaseRing C₀ D j)
        · exact Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.MonomialRefinement.refinedBaseRing_le_ring C₀ D hCR (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.MonomialRefinement.residueCoord_mem_refinedBaseRing C₀ D l)
    · intro z hz
      rw [Set.mem_singleton_iff.1 hz]
      have h1 : (D.prodUnitVars ^ N)⁻¹ ∈ C.R :=
        C.inv_mem_of_valuation_eq_one (pow_mem (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.MonomialRefinement.prodUnitVars_mem_ring C₀ D hCR) _) (by rw [map_pow, D.valuation_prodUnitVars, one_pow])
      have h2 : θ = (D.prodUnitVars ^ N)⁻¹ * θN := by rw [hθ, inv_mul_cancel_left₀ (pow_ne_zero _ D.prodUnitVars_ne_zero)]
      rw [h2]; exact mul_mem h1 (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.MonomialRefinement.scaledRoot_mem_ring C₀ D hCR)
  rw [hstd.2.2.2.2.2]
  rw [hCR] at hle ⊢
  exact Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.centerSubalgebra_le_centerSubalgebra hle

end Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.MonomialRefinement
