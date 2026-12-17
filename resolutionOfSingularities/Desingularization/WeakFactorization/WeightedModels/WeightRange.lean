import Desingularization.WeakFactorization.WeightedModels.NormalizedBlowupMembership
import Desingularization.Statements
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.CloseUpSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.IdealSheafBasicsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LocallyGeneratedIdealsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupPropertiesSupplement
import Desingularization.StatementDefinitionsSupplement
namespace Desingularization.WeakFactorization.WeightedModels
open Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.BirationalAlgebra Desingularization.WeakFactorization

universe u

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem isLocal_of_mem_variety [Desingularization.PerfectBaseField k] {W : _root_.Desingularization.LogRegularModels.Model k K} {R : Subalgebra k K} (hW : _root_.Desingularization.LogRegularModels.IsNormalVariety W) (hR : R ∈ W) :
    Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra R := by
  obtain ⟨⟨s, -, -, -, rfl⟩, -⟩ := hW
  simp only [Set.mem_iUnion] at hR
  obtain ⟨A, -, p, hp, rfl⟩ := hR
  exact Localizations.isLocalSubalgebra_localizationAt hp

theorem invertedCone_empty (C : ToricChart k K) : C.invertedCone ∅ = C.exponentCone := by
  ext m
  simp [ToricChart.invertedCone, ToricChart.exponentCone]

theorem boundaryWeightProductExponentsOff_empty (C : ToricChart k K) (Q : Set (Fin C.dim → ℤ)) (S : Finset ℤ) :
    C.boundaryWeightProductExponentsOff Q ∅ S = C.boundaryWeightProductExponents Q S := by
  ext m
  simp [ToricChart.boundaryWeightProductExponentsOff, ToricChart.boundaryWeightProductExponents,
    ToricChart.boundaryExponentsOff, ToricChart.boundaryExponents]

theorem monomial_mem_of_weight_zero [Desingularization.PerfectBaseField k] {C : ToricChart k K} {R0 : Subalgebra k K} (hs : C.IsSmoothAt R0) {m : Fin C.dim → ℤ}
    (hm : m ∈ C.exponentCone) (hw : C.weight m = 0) : C.monomial m ∈ R0 := by
  obtain ⟨A0, d, W, -, hR0, -, hle, -⟩ := hs
  obtain ⟨p, -, rfl⟩ := hR0
  have hker : m ∈ C.weightHom.ker := by
    rw [AddMonoidHom.mem_ker]
    exact hw
  have h1 : C.monomial m ∈ Desingularization.SemistableReduction.BallFamilies.monoidSubalgebra k
      (fun m : C.weightHom.ker => C.monomial ↑m) {m : C.weightHom.ker | ↑m ∈ C.exponentCone} W := by
    show C.monomial m ∈ Algebra.adjoin k _
    exact Algebra.subset_adjoin (Set.mem_union_left _ ⟨⟨m, hker⟩, hm, rfl⟩)
  show C.monomial m ∈ Algebra.adjoin k _
  exact Algebra.subset_adjoin (Set.mem_union_left _ (hle h1))

theorem adjoinMonomials_zeroWeight_eq [Desingularization.PerfectBaseField k] {C : ToricChart k K} {R0 : Subalgebra k K} (hO : C.center = R0) (hs : C.IsSmoothAt R0) :
    C.adjoinMonomials {m | m ∈ C.invertedCone ∅ ∧ C.weight m = 0} = R0 := by
  unfold ToricChart.adjoinMonomials
  apply le_antisymm
  · refine Algebra.adjoin_le ?_
    rintro x (hx | ⟨m, ⟨hm, hw⟩, rfl⟩)
    · rw [← hO]
      exact hx
    · rw [invertedCone_empty] at hm
      exact monomial_mem_of_weight_zero hs hm hw
  · intro x hx
    refine Algebra.subset_adjoin (Set.mem_union_left _ ?_)
    rw [hO]
    exact hx

theorem mem_weightRange {N' : ℕ} {l : ℤ} : l ∈ weightRange N' ↔ l ≠ 0 ∧ -(N' : ℤ) ≤ l ∧ l ≤ N' := by
  unfold weightRange
  rw [Finset.mem_erase, Finset.mem_Icc]

theorem sum_weightRange_eq_zero (N' : ℕ) : ∑ l ∈ weightRange N', l = 0 := by
  have h : ∑ l ∈ weightRange N', l = ∑ l ∈ weightRange N', -l := by
    refine Finset.sum_nbij' (fun l => -l) (fun l => -l) ?_ ?_ ?_ ?_ ?_
    · intro a ha
      rw [mem_weightRange] at *
      omega
    · intro a ha
      rw [mem_weightRange] at *
      omega
    · intro a _
      simp
    · intro a _
      simp
    · intro a _
      simp
  rw [Finset.sum_neg_distrib] at h
  linarith

theorem normalized_mono {C : ToricChart k K} {N' N'' : ℕ} (h : N' ≤ N'') (hC : C.IsNormalized N') :
    C.IsNormalized N'' := by
  exact ⟨fun j => (hC.1 j).trans (by exact_mod_cast h), hC.2⟩

theorem weight_mem_weightRange {C : ToricChart k K} {N' : ℕ} (hC : C.IsNormalized N') (hW : C.WeightsAdmissible) (j : Fin C.dim)
    (h1 : C.numBoundaryCoords ≤ (j : ℕ)) (h2 : (j : ℕ) < C.numPolynomialCoords) : C.coordWeight j ∈ weightRange N' := by
  rw [mem_weightRange]
  have hb := abs_le.mp (hC.1 j)
  exact ⟨hW.1 j h1 h2, hb.1, hb.2⟩

end

section
variable {k K L : Type u} [Field k] [Field K] [Algebra k K] [Field L] [Algebra k L]

theorem exists_mem_cone_weight_eq {F : GradedExtension k K L} {Y : _root_.Desingularization.LogRegularModels.Model k K} {I : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {Wd : Wall F Y I} {R0 : Subalgebra k K}
    {C : ToricChart k K} (hR0 : R0 ∈ Wd.space) (hC : C.IsChartAt F Wd R0) (l : ℤ) : ∃ m ∈ C.exponentCone, C.weight m = l := by
  obtain ⟨f, hf, hf0⟩ := Wd.weightIdeal_ne_zero l R0 hR0
  rw [hC.2.1 l] at hf
  by_contra hne
  simp only [not_exists, not_and] at hne
  have hS : C.monomial '' {m | m ∈ C.exponentCone ∧ C.weight m = l} = ∅ := by
    ext x
    simp only [Set.mem_image, Set.mem_empty_iff_false, iff_false]
    rintro ⟨m, ⟨hm, hw⟩, -⟩
    exact hne m hm hw
  rw [hS] at hf
  simp [Desingularization.LogRegularModels.spanIn] at hf
  exact hf0 hf

end

end Desingularization.WeakFactorization.WeightedModels
