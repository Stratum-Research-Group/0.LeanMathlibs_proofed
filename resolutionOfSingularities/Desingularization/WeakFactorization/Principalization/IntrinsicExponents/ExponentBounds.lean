import Desingularization.WeakFactorization.Principalization.IntrinsicExponents.PowerIdeals
import Desingularization.WeakFactorization.MonomialTowers.MonomialIdealPairs.BirationalAlgebraFacts.BirationalAlgebraFacts
import Desingularization.Statements
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.SemistableReduction.LocalMonomialization.MonomializationReductionsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.CloseUpSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.DvrNonunitRadicalSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.GoodLocusPropertiesSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.IdealSheafBasicsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LocallyGeneratedIdealsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LogChartLocalPropertiesSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.SncOfEtaleLogChartSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.StratumOrdersSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupPropertiesSupplement
import Desingularization.StatementDefinitionsSupplement
namespace Desingularization.WeakFactorization.Principalization.IntrinsicExponents
open Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.BirationalAlgebra Desingularization.WeakFactorization.MonomialTowers
universe u

section
variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {K : Type u} [Field K] [Algebra k K]

theorem isPoint_of_mem_snc_model {X : _root_.Desingularization.LogRegularModels.Model k K} {π : _root_.Desingularization.LogRegularModels.IdealSheaf k K} (hX : SncSpace X π) {R : Subalgebra k K} (hR : R ∈ X) :
    Desingularization.SemistableReduction.BirationalAlgebra.IsPoint R ∧ Desingularization.SemistableReduction.SingularLocusIdeals.IsEssentiallyFiniteType R := by
  have hpt := Desingularization.SemistableReduction.BirationalAlgebra.NormalizedBlowupModelProperties.isPoint_of_mem_variety hX.is_variety hR
  refine ⟨hpt, ?_⟩
  obtain ⟨A, hA, hRA⟩ := hpt
  have hA' : A.FG ∧ (∀ (x : K), ∃ a ∈ A, ∃ b ∈ A, b ≠ 0 ∧ x = a / b) ∧ ∀ (x : K), IsIntegral (↥A) x → x ∈ A := hA
  exact ⟨A, hA'.1, hA'.2.1, hRA⟩

theorem castAdd_notMem_image_natAdd {r c : ℕ} (i : Fin r) :
    Fin.castAdd c i ∉ (Finset.univ.image (Fin.natAdd r) : Finset (Fin (r + c))) := by
  simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
  intro j hj
  have h := congrArg Fin.val hj
  have hi := i.isLt
  simp at h
  omega

private theorem coe_prod_parameterCoords_append_zero {R : Subalgebra k K} {πR : Set K}
    (C : _root_.Desingularization.LogRegularModels.LogCoordinates R πR) (hC : Desingularization.SemistableReduction.SingularLocusIdeals.IsSncLogCoord C) (b : Fin C.r → ℕ) :
    ((∏ i, Desingularization.SemistableReduction.SingularLocusIdeals.SncLogCoordProperties.parameterCoords C hC i ^ (Fin.append b (0 : Fin C.c → ℕ)) i : ↥R) : K) =
      monomial C b := by
  rw [Fin.prod_univ_add]
  simp [Desingularization.SemistableReduction.SingularLocusIdeals.SncLogCoordProperties.parameterCoords.eq_1, monomial]

private theorem coe_parameterCoords_natAdd {R : Subalgebra k K} {πR : Set K}
    (C : _root_.Desingularization.LogRegularModels.LogCoordinates R πR) (hC : Desingularization.SemistableReduction.SingularLocusIdeals.IsSncLogCoord C) (l : Fin C.c) :
    ((Desingularization.SemistableReduction.SingularLocusIdeals.SncLogCoordProperties.parameterCoords C hC (Fin.natAdd C.r l) : ↥R) : K) = C.y l := by
  simp [Desingularization.SemistableReduction.SingularLocusIdeals.SncLogCoordProperties.parameterCoords.eq_1]

theorem exists_exponent_le_of_mem_spanIn_monomials_parameters {R : Subalgebra k K} (hpt : Desingularization.SemistableReduction.BirationalAlgebra.IsPoint R) {πR : Set K}
    (C : _root_.Desingularization.LogRegularModels.LogCoordinates R πR) (hC : SncCoordinates C) (S : Set (Fin C.r → ℕ)) (c : Fin C.r → ℕ)
    (h : monomial C c ∈ _root_.Desingularization.LogRegularModels.spanIn R (monomial C '' S ∪ Set.range C.y)) : ∃ b ∈ S, b ≤ c := by
  classical
  have hC' : Desingularization.SemistableReduction.SingularLocusIdeals.IsSncLogCoord C := hC
  obtain ⟨hloc, -, -, hnoeth, -⟩ :=
    Desingularization.SemistableReduction.BirationalAlgebra.Localizations.isLocal_isNormal_essFiniteType_of_isPoint hpt
  have : IsLocalRing ↥R :=
    Desingularization.SemistableReduction.BirationalAlgebra.AwaySubalgebras.isLocalRing_of_isLocalSubalgebra hloc
  have : IsNoetherianRing ↥R := hnoeth
  obtain ⟨z, hz⟩ : ∃ z, z = Desingularization.SemistableReduction.SingularLocusIdeals.SncLogCoordProperties.parameterCoords C hC' := ⟨_, rfl⟩
  have hspan : Ideal.span (Set.range z) = IsLocalRing.maximalIdeal ↥R := by
    rw [hz]; exact Desingularization.SemistableReduction.SingularLocusIdeals.SncLogCoordProperties.span_range_parameterCoords_eq_maximalIdeal C hC'
  have hdim : ringKrullDim ↥R = ↑(C.r + C.c) :=
    Desingularization.SemistableReduction.SingularLocusIdeals.SncLogCoordProperties.ringKrullDim_eq_latticeRank_add_numFreeParams
      (Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.dimensionFormulaAtPoint k
        (Desingularization.SemistableReduction.BirationalAlgebra.subalgebraSpectrumProperties k)
        (Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.dimensionFormula k)) C hpt
  have hP : ∀ U : Finset (Fin (C.r + C.c)), (Ideal.span (z '' (U : Set (Fin (C.r + C.c))))).IsPrime :=
    Desingularization.NormalCrossings.CoordinateIdeals.isPrime_span_image hspan hdim
  have hN : ∀ (U : Finset (Fin (C.r + C.c))) (j : Fin (C.r + C.c)), j ∉ U →
      z j ∉ Ideal.span (z '' (U : Set (Fin (C.r + C.c)))) :=
    fun U j hj => Desingularization.NormalCrossings.CoordinateIdeals.apply_notMem_span_image_of_notMem hspan hdim U j hj
  have hcoe : ∀ b : Fin C.r → ℕ, ((∏ i, z i ^ (Fin.append b (0 : Fin C.c → ℕ)) i : ↥R) : K) = monomial C b := by
    intro b; rw [hz]; exact coe_prod_parameterCoords_append_zero C hC' b
  have hsub : monomial C '' S ∪ Set.range C.y ⊆ Subtype.val ''
      ((fun b => ∏ i, z i ^ b i) '' ((fun b => Fin.append b (0 : Fin C.c → ℕ)) '' S) ∪
        z '' ((Finset.univ.image (Fin.natAdd C.r) : Finset (Fin (C.r + C.c))) : Set (Fin (C.r + C.c)))) := by
    rintro x (⟨b, hb, rfl⟩ | ⟨l, rfl⟩)
    · exact ⟨_, Or.inl ⟨Fin.append b (0 : Fin C.c → ℕ), ⟨b, hb, rfl⟩, rfl⟩, hcoe b⟩
    · refine ⟨z (Fin.natAdd C.r l), Or.inr ⟨Fin.natAdd C.r l, ?_, rfl⟩, ?_⟩
      · exact Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ l))
      · rw [hz]; exact coe_parameterCoords_natAdd C hC' l
  have h2 : monomial C c ∈ _root_.Desingularization.LogRegularModels.spanIn R (Subtype.val ''
      ((fun b => ∏ i, z i ^ b i) '' ((fun b => Fin.append b (0 : Fin C.c → ℕ)) '' S) ∪
        z '' ((Finset.univ.image (Fin.natAdd C.r) : Finset (Fin (C.r + C.c))) : Set (Fin (C.r + C.c))))) := by
    unfold _root_.Desingularization.LogRegularModels.spanIn at h ⊢
    exact Submodule.span_mono hsub h
  rw [Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.SncRegularity.spanIn_image_eq_image_span] at h2
  obtain ⟨x, hx, hxe⟩ := h2
  have hxeq : x = ∏ i, z i ^ (Fin.append c (0 : Fin C.c → ℕ)) i := Subtype.ext (hxe.trans (hcoe c).symm)
  rw [hxeq, Ideal.span_union] at hx
  have hcY : ∀ i ∈ (Finset.univ.image (Fin.natAdd C.r) : Finset (Fin (C.r + C.c))),
      (Fin.append c (0 : Fin C.c → ℕ)) i = 0 := by
    intro i hi
    obtain ⟨l, -, rfl⟩ := Finset.mem_image.mp hi
    simp
  obtain ⟨b', hb', hle⟩ := exists_exponent_le_of_mem_span hP hN _ _ _ hcY hx
  obtain ⟨b, hb, rfl⟩ := hb'
  refine ⟨b, hb, ?_⟩
  intro j
  have hj := hle (Fin.castAdd C.c j) (castAdd_notMem_image_natAdd j)
  simpa using hj

theorem exists_exponent_le_of_mem_model {X : _root_.Desingularization.LogRegularModels.Model k K} {π : _root_.Desingularization.LogRegularModels.IdealSheaf k K} (hX : SncSpace X π) {R : Subalgebra k K} (hR : R ∈ X)
    (C : _root_.Desingularization.LogRegularModels.LogCoordinates R (π R)) (hC : SncCoordinates C) (S : Set (Fin C.r → ℕ)) (c : Fin C.r → ℕ)
    (h : monomial C c ∈ _root_.Desingularization.LogRegularModels.spanIn R (monomial C '' S ∪ Set.range C.y)) : ∃ b ∈ S, b ≤ c := by
  exact exists_exponent_le_of_mem_spanIn_monomials_parameters (isPoint_of_mem_snc_model hX hR).1 C hC S c h

theorem exists_exponent_le_of_mem_spanIn_monomials {R : Subalgebra k K} (hpt : Desingularization.SemistableReduction.BirationalAlgebra.IsPoint R) {πR : Set K}
    (C : _root_.Desingularization.LogRegularModels.LogCoordinates R πR) (hC : SncCoordinates C) (S : Set (Fin C.r → ℕ)) (c : Fin C.r → ℕ)
    (h : monomial C c ∈ _root_.Desingularization.LogRegularModels.spanIn R (monomial C '' S)) : ∃ b ∈ S, b ≤ c := by
  refine exists_exponent_le_of_mem_spanIn_monomials_parameters hpt C hC S c ?_
  unfold _root_.Desingularization.LogRegularModels.spanIn at h ⊢
  exact Submodule.span_mono Set.subset_union_left h

end
end Desingularization.WeakFactorization.Principalization.IntrinsicExponents
