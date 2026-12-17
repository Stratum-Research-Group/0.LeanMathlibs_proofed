import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.LogChartNearGoodPoint
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.LogMonomialIndependence
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.AlgebraicIndependenceByTrdeg
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.FormallyUnramifiedAtPoint
noncomputable section
open scoped BigOperators
namespace Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.LogChartsNearGoodPoints
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts
universe u

section
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]

theorem laurentMonomial_mem_adjoin {r c d : ℕ} (e : Fin r → Kˣ) (y : Fin c → K) (W : Fin d → K) (a : Fin r → ℤ) :
    laurentMonomial e a ∈ IntermediateField.adjoin k (Set.range (Sum.elim (fun i => (e i : K)) (Sum.elim y W))) := by
  simp only [laurentMonomial, Units.coe_prod, Units.val_zpow_eq_zpow_val]
  exact prod_mem fun i _ => zpow_mem (IntermediateField.subset_adjoin _ _
    (Set.mem_range_self (f := Sum.elim (fun i => (e i : K)) (Sum.elim y W)) (Sum.inl i))) _
end

theorem chartLogCoordinatesIndependent_of_dimensionFormula (k : Type u) [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] (hB : SpecLocalizationProperties vk) (_hD : (DimensionFormulaFiniteType (k := k))) : ChartLogCoordinatesIndependent vk := by
  intro K _ _ A R πR hA hR C hP
  classical
  set P := monoidTermAlgebra (vk := vk) C.e C.monoid C.y C.W with hPdef
  have hAR : A ≤ R := ((hB.spec_iff.1 hR).2).1
  have hPR : P ≤ R := hP.trans hAR
  have hPt : IsPoint R := ⟨A, hA, hR⟩
  set G0 : Set K := {f | ∃ q ∈ C.monoid, q.1 ≠ 0 ∧ (q.1⁻¹, -q.2) ∉ C.monoid ∧ f = monomialTerm C.e q} ∪ Set.range C.y
  have hG0P : G0 ⊆ P := by
    rintro f (⟨q, hq, -, -, rfl⟩ | ⟨i, rfl⟩)
    · exact Algebra.subset_adjoin (Or.inl (Or.inl ⟨q, hq, rfl⟩))
    · exact Algebra.subset_adjoin (Or.inl (Or.inr ⟨i, rfl⟩))
  have hmax : nonunitsIn R ⊆ span R G0 := by rw [C.maxl]; exact subset_rfl
  have hUn := formallyUnramified_of_isPoint hB hPR hPt hG0P (nonunitGenerators_subset_nonunitsIn C) hmax
    (fun i => Algebra.subset_adjoin (Or.inr ⟨i, rfl⟩)) C.sep
  obtain ⟨-, -, -, -, hFrac, -, hEssFiniteType⟩ := hB.pt hPt
  set x : Fin C.r ⊕ Fin C.c ⊕ Fin C.d → K := Sum.elim (fun i => (C.e i : K)) (Sum.elim C.y C.W)
  set E := IntermediateField.adjoin k (Set.range x)
  have hPE : P ≤ E.toSubalgebra.restrictScalars vk.integer :=
    monoidTermAlgebra_le _ _ _ _ _ (fun q _ => E.mul_mem (E.algebraMap_mem q.1) (laurentMonomial_mem_adjoin C.e C.y C.W q.2))
      (fun i => IntermediateField.subset_adjoin _ _ (Set.mem_range_self (f := x) (Sum.inr (Sum.inl i))))
      (fun i => IntermediateField.subset_adjoin _ _ (Set.mem_range_self (f := x) (Sum.inr (Sum.inr i))))
  let _ : Algebra P R := (Subalgebra.inclusion hPR).toRingHom.toAlgebra
  have : Algebra.FormallyUnramified P R := hUn
  have : IsFractionRing R K := hFrac
  have : Algebra.FormallyUnramified R K := Algebra.FormallyUnramified.of_isLocalization (nonZeroDivisors R)
  have : IsScalarTower P R K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : Algebra.FormallyUnramified P K := Algebra.FormallyUnramified.comp P R K
  let _ : Algebra P E := ((algebraMap P K).codRestrict E fun z => hPE z.2).toAlgebra
  have : IsScalarTower P E K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : Algebra.FormallyUnramified E K := Algebra.FormallyUnramified.of_restrictScalars P E K
  have : Algebra.EssFiniteType vk.integer R := hEssFiniteType
  have : Algebra.EssFiniteType R K := Algebra.EssFiniteType.of_isLocalization K (nonZeroDivisors R)
  have : Algebra.EssFiniteType vk.integer K := Algebra.EssFiniteType.comp vk.integer R K
  have : IsScalarTower vk.integer E K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : Algebra.EssFiniteType E K := Algebra.EssFiniteType.of_comp vk.integer E K
  have hsep : Algebra.IsSeparable E K := (Algebra.FormallyUnramified.iff_isSeparable E K).1 inferInstance
  have halg : Algebra.IsAlgebraic E K := inferInstance
  have h0 : Algebra.trdeg E K = 0 := by rw [trdeg_eq_zero_iff]; exact halg
  have hE := trdeg_add_eq (R := k) (S := E) (A := K)
  rw [h0, add_zero] at hE
  have hcard : Fintype.card (Fin C.r ⊕ Fin C.c ⊕ Fin C.d) = C.r + C.c + C.d := by
    simp [Fintype.card_sum, add_assoc]
  have hind : AlgebraicIndependent k x := by
    refine algebraicIndependent_of_trdeg_le_trdeg_adjoin x (by rw [hcard]; exact C.dim) ?_
    rw [hcard, hE, C.dim]
  exact logMonomialsLinearIndependent_of_algebraicIndependent C.e C.monoid C.y C.W hind

end Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.LogChartsNearGoodPoints
