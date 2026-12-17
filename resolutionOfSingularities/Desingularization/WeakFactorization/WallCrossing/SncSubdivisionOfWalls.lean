import Desingularization.WeakFactorization.WallCrossing.BoundaryConditions
import Desingularization.WeakFactorization.MonomialTowers.PrincipalBoundaryChange.LogCoordinates
import Desingularization.Statements
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.RegularParametersSupplement
import Desingularization.SemistableReduction.LocalMonomialization.MonomializationReductionsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.CloseUpSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.GoodLocusPropertiesSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.IdealSheafBasicsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LocallyGeneratedIdealsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LogChartLocalPropertiesSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.SncOfEtaleLogChartSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupPropertiesSupplement
import Desingularization.StatementDefinitionsSupplement
namespace Desingularization.WeakFactorization.WallCrossing
open Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.SingularLocusIdeals Desingularization.WeakFactorization Desingularization.WeakFactorization.MonomialTowers.PrincipalBoundaryChange

universe u

section
variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {K : Type u} [Field K] [Algebra k K]

theorem exists_log_coordinates_of_transverse {X : _root_.Desingularization.LogRegularModels.Model k K} {D t : _root_.Desingularization.LogRegularModels.IdealSheaf k K} (hX : _root_.Desingularization.LogRegularModels.IsNormalVariety X) (hD : _root_.Desingularization.LogRegularModels.IsCoherentIdeal X D) (ht : _root_.Desingularization.LogRegularModels.IsCoherentIdeal X t)
    (hpr : ∀ R ∈ X, Desingularization.SemistableReduction.BallPresentations.IsPrincipalAt t R) (hO : Desingularization.LogResolution.RegularSystemMonomials.OneMemOfOneMem X D t) {R : Subalgebra k K} (hR : R ∈ X)
    (Cd : _root_.Desingularization.LogRegularModels.LogCoordinates R (D R)) (hsnc : Desingularization.SemistableReduction.SingularLocusIdeals.IsSncLogCoord Cd) :
    ∃ C' : _root_.Desingularization.LogRegularModels.LogCoordinates R (t R), Desingularization.SemistableReduction.SingularLocusIdeals.IsSncLogCoord C' ∧
      Set.range (fun i => ((C'.e i : Kˣ) : K)) ∪ Set.range C'.y =
        Set.range (fun i => ((Cd.e i : Kˣ) : K)) ∪ Set.range Cd.y := by
  classical
  obtain ⟨g, hg⟩ := hpr R hR
  have hrad : D R ⊆ _root_.Desingularization.LogRegularModels.radical R {g} :=
    boundary_subset_radical_generator hX hD ht hO hR hg
  obtain ⟨⟨s, -, -, hsA, hXs⟩, -⟩ := hX
  have hR' : R ∈ X := hR
  rw [hXs] at hR'
  simp only [Set.mem_iUnion] at hR'
  obtain ⟨A, hAs, hRA⟩ := hR'
  have hAchart := hsA A hAs
  have hspec : _root_.Desingularization.LogRegularModels.spec A ⊆ X := by
    rw [hXs]
    exact Set.subset_biUnion_of_mem (u := fun B => _root_.Desingularization.LogRegularModels.spec B) hAs
  obtain ⟨S, -, hSA, ⟨f, hfS, hf0⟩, hSt⟩ := ht A hAchart hspec
  have htR : t R = _root_.Desingularization.LogRegularModels.spanIn R S := hSt R hRA
  have hAR : A ≤ R := by
    obtain ⟨p, -, rfl⟩ := hRA
    intro x hx
    exact Algebra.subset_adjoin (Or.inl hx)
  have hgR : g ∈ R := by
    have hgt : g ∈ t R := by
      rw [hg]
      exact Submodule.subset_span (Set.mem_singleton g)
    rw [htR] at hgt
    have hgs : g ∈ Submodule.span (↥R) S := hgt
    refine Submodule.span_induction (p := fun x _ => x ∈ R) ?_ ?_ ?_ ?_ hgs
    · intro x hx
      exact hAR (hSA hx)
    · exact R.zero_mem
    · intro x y _ _ hx hy
      exact R.add_mem hx hy
    · intro a x _ hx
      rw [Subalgebra.smul_def]
      exact R.mul_mem a.2 hx
  have hg0 : g ≠ 0 := by
    rintro rfl
    have hf : f ∈ t R := by
      rw [htR]
      exact Submodule.subset_span hfS
    rw [hg] at hf
    have hf' : f ∈ Submodule.span (↥R) ({0} : Set K) := hf
    rw [Submodule.span_singleton_eq_bot.mpr rfl] at hf'
    exact hf0 ((Submodule.mem_bot _).1 hf')
  have hEFT : IsEssentiallyFiniteType R := ⟨A, hAchart.1, hAchart.2.1, hRA⟩
  exact exists_logCoord_of_principal_boundary Cd hsnc hEFT hg hgR hg0 hrad

end

theorem snc_subdivision_snc (k : Type u) [Field k] [Desingularization.PerfectBaseField k] : SncOfPrincipalOff k := by
  intro K _ _ X D t hX hD ht hpr _htR hO hDsnc R hR
  obtain ⟨Cd, hCd⟩ := hDsnc R hR
  obtain ⟨C', hC', -⟩ := exists_log_coordinates_of_transverse hX hD ht hpr hO hR Cd hCd
  exact Exists.intro C' hC'

theorem snc_subdivision (k : Type u) [Field k] [Desingularization.PerfectBaseField k] : PermissibleCenterOfSubDivisor k := by
  intro K _ _ X D t C hX hD ht hpr _htR hO _hDsnc hC
  unfold IsPermissibleCenter at hC ⊢
  refine And.intro hC.1 ?_
  intro R hR h1
  obtain ⟨Cd, hCd, S, T, hCR⟩ := hC.2 R hR h1
  obtain ⟨C', hC', hrange⟩ := exists_log_coordinates_of_transverse hX hD ht hpr hO hR Cd hCd
  classical
  set P : Set K := (fun i => ((Cd.e i : Kˣ) : K)) '' (S : Set (Fin Cd.r)) ∪ Cd.y '' (T : Set (Fin Cd.c)) with hP
  refine ⟨C', hC', Finset.univ.filter (fun i => ((C'.e i : Kˣ) : K) ∈ P),
    Finset.univ.filter (fun l => C'.y l ∈ P), ?_⟩
  have key : (fun i => ((C'.e i : Kˣ) : K)) '' ((Finset.univ.filter (fun i => ((C'.e i : Kˣ) : K) ∈ P) : Finset (Fin C'.r)) : Set (Fin C'.r)) ∪
      C'.y '' ((Finset.univ.filter (fun l => C'.y l ∈ P) : Finset (Fin C'.c)) : Set (Fin C'.c)) = P := by
    ext x
    constructor
    · rintro (⟨i, hi, rfl⟩ | ⟨l, hl, rfl⟩)
      · exact (Finset.mem_filter.1 hi).2
      · exact (Finset.mem_filter.1 hl).2
    · intro hx
      have hx' : x ∈ Set.range (fun i => ((C'.e i : Kˣ) : K)) ∪ Set.range C'.y := by
        rw [hrange]
        rcases hx with ⟨i, -, rfl⟩ | ⟨l, -, rfl⟩
        · exact Or.inl ⟨i, rfl⟩
        · exact Or.inr ⟨l, rfl⟩
      rcases hx' with ⟨i, rfl⟩ | ⟨l, rfl⟩
      · exact Or.inl ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, hx⟩, rfl⟩
      · exact Or.inr ⟨l, Finset.mem_filter.2 ⟨Finset.mem_univ _, hx⟩, rfl⟩
  rw [hCR, key]

end Desingularization.WeakFactorization.WallCrossing
