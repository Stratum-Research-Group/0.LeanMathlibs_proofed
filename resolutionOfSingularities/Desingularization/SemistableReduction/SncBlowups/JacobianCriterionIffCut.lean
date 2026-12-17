import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.SncBlowups.HeightAndTrdeg
import Desingularization.SemistableReduction.SncBlowups.UnitJacobianDeterminant
import Desingularization.SemistableReduction.LogChartAlgebra.DimensionFormula
open scoped BigOperators
namespace Desingularization.SemistableReduction.SingularLocusIdeals
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.CommutativeAlgebraAndCones Desingularization.SemistableReduction.SingularLocusIdeals.JacobianCriterionIffCut
universe u

theorem jacobianCriterionIffCut_of_dimensionFormula {k : Type u} [Field k] (hS : SncLogCoordProperties k) (hB : SubalgebraSpectrumProperties k) (hD : Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.DimensionFormula k) :
    JacobianCriterionIffCut k := by
  intro K K' _ _ _ _ π ξ R ρ c hR hξ hρ h1 hG htr
  obtain ⟨A, hAfg, hAf, hRA⟩ := hR
  have hRloc : IsLocalSubalgebra R := (hB.spec_iff.mp hRA).1
  have hRξ : R ≤ ξ := (hB.spec_iff.mp hξ).2.1
  constructor
  · rintro ⟨f, D, hfI, hDR, hdet⟩
    obtain ⟨C⟩ := hG
    have hr : C.r = 0 := latticeRank_eq_zero_of_one_mem hB C hRloc h1
    have : IsEmpty (Fin C.r) := by rw [hr]; infer_instance
    have hmaxl : Desingularization.LogRegularModels.nonUnits R = Desingularization.LogRegularModels.spanIn R (Set.range C.y) := by
      rw [C.maxl, Set.union_eq_right.mpr]
      rintro x ⟨a, _, ha, _⟩; exact absurd (Subsingleton.elim a 0) ha
    have hy : ∀ j, C.y j ∈ Desingularization.LogRegularModels.nonUnits R := fun j => by rw [hmaxl]; exact Submodule.subset_span ⟨j, rfl⟩
    have hfN : ∀ i, f i ∈ Desingularization.LogRegularModels.nonUnits R := fun i =>
      ⟨(hfI i).1, fun hu => ((hfI i).2 hRξ).2 ⟨hRξ hu.1, hu.2.1, hRξ hu.2.2⟩⟩
    have hcoef : ∀ i, ∃ g : Fin C.c → R, ∑ j, g j • C.y j = f i := fun i => by
      have := hfN i; rw [hmaxl] at this
      exact (Submodule.mem_span_range_iff_exists_fun R).mp this
    choose a ha using hcoef
    obtain ⟨σ, hσ⟩ := exists_isUnit_det_of_isUnitIn_jacobian_det hB hRloc C.y hy f a (fun i => (ha i).symm) D hDR hdet
    have hspan := span_range_extend_eq σ C.y f a (fun i => (ha i).symm) hσ
    let C' : Desingularization.LogRegularModels.LogCoordinates R (π R) := { C with
      y := Function.extend σ f C.y
      maxl := by
        rw [hmaxl]; unfold Desingularization.LogRegularModels.spanIn; rw [← hspan, Set.union_eq_right.mpr]
        rintro x ⟨a, _, ha, _⟩; exact absurd (Subsingleton.elim a 0) ha }
    have hr' : C'.r = 0 := hr
    have : IsEmpty (Fin C'.r) := by rw [hr']; infer_instance
    have hsncC : IsSncLogCoord C' := fun a =>
      ⟨fun _ i => isEmptyElim i, fun _ => by rw [Subsingleton.elim a 0]; exact C.Q.zero_mem⟩
    obtain ⟨ξ', hξ', hcl', -, -, htr'⟩ := hS.face C' ⟨A, hAfg, hAf, hRA⟩ hsncC ∅ (Finset.univ.map σ)
    have hyσ : ∀ l, C'.y (σ l) = f l := fun l => σ.injective.extend_apply f C.y l
    have hset : (fun i => (C'.e i : K)) '' ↑(∅ : Finset (Fin C'.r)) ∪ C'.y '' ↑(Finset.univ.map σ) =
        Set.range f := by
      rw [Finset.coe_empty, Set.image_empty, Set.empty_union, Finset.coe_map, Finset.coe_univ,
        Set.image_univ, ← Set.range_comp]
      congr 1; funext l; exact hyσ l
    rw [hset] at hcl'
    have hlocξ' : IsLocalSubalgebra ξ' := (hB.spec_iff.mp hξ').1
    have : IsLocalRing ξ' := hB.loc_iff.mp hlocξ'
    obtain ⟨K₂, _, _, ρ', hρ'⟩ := exists_isResidueMap hB (ξ := ξ')
    have htr2 := htr' K₂ ρ' hρ'
    simp only [Finset.card_empty, Finset.card_map, Finset.card_univ, Fintype.card_fin, zero_add] at htr2
    have hsub : closureIdeal ξ' R ⊆ closureIdeal ξ R := by
      rw [hcl']
      intro x hx
      obtain ⟨g, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun R).mp hx
      have hlocξ : IsLocalSubalgebra ξ := (hB.spec_iff.mp hξ).1
      refine ⟨Subalgebra.sum_mem _ fun i _ => ?_, fun _ => ?_⟩
      · rw [Subalgebra.smul_def, smul_eq_mul]; exact R.mul_mem (g i).2 (hfN i).1
      · rw [← hB.nonU_add hlocξ]
        refine Submodule.sum_mem _ fun i _ => ?_
        have : g i • f i = (⟨g i, hRξ (g i).2⟩ : ξ) • f i := rfl
        rw [this]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ((hfI i).2 hRξ))
    have heq : ξ = ξ' := eq_of_closureIdeal_subset_of_trdeg_eq hB hD hAfg hAf hRA hξ hξ' _ C.dim ρ hρ ρ' hρ' c
      (by rw [← htr, ← htr2]) hsub
    refine ⟨C', σ, hsncC, hr', ?_⟩
    rw [heq, hcl', Set.range_eq_empty (f := fun i : Fin C'.r => (C'.e i : K)), Set.empty_union]
    rw [show (fun l => C'.y (σ l)) = f from funext hyσ]
  · rintro ⟨C, b, hsnc, hr, hcl⟩
    obtain ⟨D, -, hc2, hc3, -⟩ := hS.coord C ⟨A, hAfg, hAf, hRA⟩ hsnc
    let idx : Fin c → Fin (C.r + C.c + C.d) := fun l => Fin.castAdd C.d (Fin.natAdd C.r (b l))
    have ht : ∀ l, Fin.append (Fin.append (fun i => (C.e i : K)) C.y) C.W (idx l) = C.y (b l) :=
      fun l => by simp [idx, Fin.append_left, Fin.append_right]
    refine ⟨fun l => C.y (b l), fun l => D (idx l), fun i => ?_, fun l => hc2 (idx l), ?_⟩
    · rw [hcl]; exact Submodule.subset_span (Or.inr ⟨i, rfl⟩)
    · have hm : (Matrix.of fun i l => D (idx l) (C.y (b i))) = 1 := by
        ext i l
        rw [Matrix.of_apply, ← ht i, hc3, Matrix.one_apply]
        by_cases h : i = l
        · subst h; simp
        · rw [if_neg h, if_neg]
          intro h'
          apply h
          have := congrArg Fin.val h'
          simp [idx] at this
          exact (b.injective (Fin.ext this)).symm
      rw [hm, Matrix.det_one]
      exact ⟨R.one_mem, one_ne_zero, by rw [inv_one]; exact R.one_mem⟩

theorem jacobianCriterionIffCut {k : Type u} [Field k] [Desingularization.PerfectBaseField k] (hS : SncLogCoordProperties k) (hB : SubalgebraSpectrumProperties k) : JacobianCriterionIffCut k :=
  jacobianCriterionIffCut_of_dimensionFormula hS hB (Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.dimensionFormula k)

end Desingularization.SemistableReduction.SingularLocusIdeals
