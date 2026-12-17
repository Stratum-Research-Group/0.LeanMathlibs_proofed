import Desingularization.WeakFactorization.WallCharts.OrbitPoint.LocalAlgebras
import Desingularization.Statements
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.SemistableReduction.LocalMonomialization.MonomializationReductionsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LocallyGeneratedIdealsSupplement
import Desingularization.StatementDefinitionsSupplement
open scoped BigOperators
namespace Desingularization.WeakFactorization.WallCharts
open Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.BallFamilies.HomogeneousLogCoordinates Desingularization.SemistableReduction.BallFamilies.ExistsHomogeneousLogCoord Desingularization.WeakFactorization
universe u
variable {k K L : Type u} [Field k] [Field K] [Algebra k K] [Field L] [Algebra k L]

private lemma isHomogeneous_grading_iff_muGrading (F : GradedExtension k K L) (f : L) :
    Desingularization.SemistableReduction.BirationalAlgebra.IsHomogeneous F.grading f ↔
      Desingularization.SemistableReduction.BirationalAlgebra.IsHomogeneous
        (muGrading F.embedding F.transcendental F.adjoin_eq_top) f := by
  have key : ∀ l : Fin 1 → ℤ, l = fun _ => l 0 := fun l => funext fun j => by rw [Subsingleton.elim j 0]
  unfold Desingularization.SemistableReduction.BirationalAlgebra.IsHomogeneous
  constructor
  · rintro ⟨l, hl⟩
    refine ⟨l, ?_⟩
    rw [key l] at hl ⊢
    exact (mem_muGrading_component_iff F.embedding F.transcendental F.adjoin_eq_top _ f).2 ((F.mem_grading_iff _ f).1 hl)
  · rintro ⟨l, hl⟩
    refine ⟨l, ?_⟩
    rw [key l] at hl ⊢
    exact (F.mem_grading_iff _ f).2 ((mem_muGrading_component_iff F.embedding F.transcendental F.adjoin_eq_top _ f).1 hl)

private lemma exists_ne_zero_of_logCoordinates {R : Subalgebra k L} {πR S : Set L}
    (C : _root_.Desingularization.LogRegularModels.LogCoordinates R πR)
    (hC : ∀ a, a ∈ C.Q ↔ ∀ j, 0 ≤ a j)
    (hπ : πR = _root_.Desingularization.LogRegularModels.spanIn R S) : ∃ f ∈ S, f ≠ 0 := by
  subst hπ
  obtain ⟨a₀, ha₀, -, hrad⟩ := C.bdry
  have hm0 : ((∏ j, C.e j ^ a₀ j : Lˣ) : L) ≠ 0 := Units.ne_zero _
  have hmR : ((∏ j, C.e j ^ a₀ j : Lˣ) : L) ∈ R := by
    by_cases h0 : a₀ = 0
    · subst h0
      simp only [Pi.zero_apply, zpow_zero, Finset.prod_const_one, Units.val_one]
      exact R.one_mem
    · have hmem : ((∏ j, C.e j ^ a₀ j : Lˣ) : L) ∈ _root_.Desingularization.LogRegularModels.nonUnits R := by
        rw [C.maxl]
        unfold _root_.Desingularization.LogRegularModels.spanIn
        exact Submodule.subset_span (Set.mem_union_left _ ⟨a₀, ha₀, h0, rfl⟩)
      exact hmem.1
  have hmrad : ((∏ j, C.e j ^ a₀ j : Lˣ) : L) ∈ _root_.Desingularization.LogRegularModels.radical R
      {((∏ j, C.e j ^ a₀ j : Lˣ) : L)} := by
    unfold _root_.Desingularization.LogRegularModels.radical _root_.Desingularization.LogRegularModels.spanIn
    exact ⟨hmR, 1, by rw [pow_one]; exact Submodule.subset_span rfl⟩
  rw [← hrad] at hmrad
  unfold _root_.Desingularization.LogRegularModels.radical _root_.Desingularization.LogRegularModels.spanIn at hmrad
  obtain ⟨-, n, hn⟩ := hmrad
  rw [SetLike.mem_coe, Submodule.span_coe_eq_restrictScalars, Submodule.restrictScalars_self] at hn
  by_contra hS
  simp only [not_exists, not_and, ne_eq, not_not] at hS
  have hle : Submodule.span R S ≤ ⊥ :=
    Submodule.span_le.2 fun x hx => by simp [hS x hx]
  exact pow_ne_zero n hm0 ((Submodule.mem_bot R).1 (hle hn))

theorem exists_orbitPoint_with_prime [Desingularization.PerfectBaseField k] {Y : _root_.Desingularization.LogRegularModels.Model k K} {I : _root_.Desingularization.LogRegularModels.IdealSheaf k K} (F : GradedExtension k K L) (Wd : Wall F Y I)
    {R0 : Subalgebra k K} (h : R0 ∈ Wd.space) : ∃ o : OrbitPoint F Wd R0, ∃ p : Ideal o.chartAlgebra, p.IsPrime ∧
      (∀ a : o.chartAlgebra, a ∈ p ↔ ¬ _root_.Desingularization.LogRegularModels.IsUnitIn o.localAlgebra (a : L)) ∧ Desingularization.SemistableReduction.BallFamilies.HomogeneousLogCoordinates.localizationAtLargestHomogeneousIdeal F.transcendental o.chartAlgebra_invariant p = o.localAlgebra := by
  classical
  have hb := base_field_axioms k
  have hEx : Desingularization.SemistableReduction.BallFamilies.ExistsHomogeneousLogCoord k :=
    base_field_homogeneous_coordinates k
  obtain ⟨-, hcharts, hbase, hspace, -, -⟩ := Wd.cover
  rw [hspace] at h
  simp only [Set.mem_iUnion] at h
  obtain ⟨A, hA, hR0⟩ := h
  obtain ⟨hAff, hAinv, -⟩ := hcharts A hA
  have hinv := invariant_of_graded_field F hAinv
  have hloc : Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra R0 :=
    (hb.spec_iff.1 hR0).1
  have hA0 : A.comap F.embedding ≤ R0 := by
    obtain ⟨q, -, hq⟩ := hR0
    rw [hq]
    exact le_localizationAt _ _
  have hPprime := centerIdeal_isPrime F.embedding F.transcendental A hinv R0 hb hloc hA0
  have hcore : largestHomogeneousIdealIn F.embedding F.gradingElement A F.transcendental hinv
      (contractionIdeal F.embedding F.transcendental A hinv R0 hb hloc) =
      contractionIdeal F.embedding F.transcendental A hinv R0 hb hloc := by
    unfold largestHomogeneousIdealIn
    letI := gradedRing F.embedding F.gradingElement A F.transcendental hinv
    exact Ideal.IsHomogeneous.toIdeal_homogeneousCore_eq_self
      (centerIdeal_isHomogeneous F.embedding F.transcendental A hinv R0 hb hloc)
  have hloc_eq : localizationAtLargestHomogeneousIdeal F.transcendental hinv
      (contractionIdeal F.embedding F.transcendental A hinv R0 hb hloc) =
      centerLocalization F.embedding F.transcendental A hinv R0 hb hloc := by
    unfold localizationAtLargestHomogeneousIdeal centerLocalization
    rw [hcore]
  have hRl_spec := centerLocalization_mem_spec F.embedding F.transcendental A hinv R0 hb hloc hA0
  have hRl_base : centerLocalization F.embedding F.transcendental A hinv R0 hb hloc ∈ Wd.base := by
    rw [hbase]
    exact Set.mem_biUnion hA hRl_spec
  have hspecA : _root_.Desingularization.LogRegularModels.spec A ⊆ Wd.base := by
    rw [hbase]
    exact Set.subset_biUnion_of_mem (u := fun A => _root_.Desingularization.LogRegularModels.spec A) hA
  obtain ⟨c, hc⟩ := Wd.snc_boundary _ hRl_base
  obtain ⟨S, hSA, hShom, hSspan⟩ := Wd.invariant_boundary A hAff hAinv hspecA
  have hS0 := exists_ne_zero_of_logCoordinates c hc (hSspan _ hRl_spec)
  have hnon : _root_.Desingularization.LogRegularModels.nonUnits
      (centerLocalization F.embedding F.transcendental A hinv R0 hb hloc) =
      _root_.Desingularization.LogRegularModels.spanIn
        (centerLocalization F.embedding F.transcendental A hinv R0 hb hloc)
        {f | f ∈ A ∧ f ∈ _root_.Desingularization.LogRegularModels.nonUnits
          (centerLocalization F.embedding F.transcendental A hinv R0 hb hloc) ∧
          Desingularization.SemistableReduction.BirationalAlgebra.IsHomogeneous F.grading f} := by
    have h1 := nonUnits_localization_eq_span_homogeneous hb F.transcendental hinv hPprime F.adjoin_eq_top
    rw [hloc_eq] at h1
    simp only [isHomogeneous_grading_iff_muGrading F]
    exact h1
  obtain ⟨c', he, hy, -, hr, hQ⟩ := hEx F.grading Wd.boundary A _ S hAff hAinv hRl_spec hnon hSA hShom hS0
    (hSspan _ hRl_spec) c
  refine ⟨{ chartAlgebra := A
            chartAlgebra_mem_charts := hA
            base_mem_spec := hR0
            chartAlgebra_invariant := hinv
            localAlgebra := centerLocalization F.embedding F.transcendental A hinv R0 hb hloc
            localAlgebra_mem_spec := hRl_spec
            comap_localAlgebra := comap_centerLocalization F.embedding F.transcendental A hinv R0 hb hloc hR0 hA0
            exists_eq_unit_mul_of_hasWeight := fun hx hw =>
              exists_eq_mul_of_mem_centerLocalization F.embedding F.transcendental A hinv R0 hb hloc hA0 hx hw
            isU := ?_
            logCoords := c'
            mem_exponentCone_iff_nonneg := ?_
            isHomogeneous_monomialCoord := fun j => isHomogeneous_of_mem_gradedPiece F (he j)
            isHomogeneous_freeCoord := fun j => isHomogeneous_of_mem_gradedPiece F (hy j) },
    contractionIdeal F.embedding F.transcendental A hinv R0 hb hloc, hPprime, ?_, hloc_eq⟩
  · intro n a ha hw
    have h1 := isUnitIn_centerLocalization_iff F.embedding F.transcendental A hinv R0 hb hloc hA0 ⟨a, ha⟩
    have h2 := not_mem_centerIdeal_iff_of_homogeneous F.embedding F.transcendental A hinv R0 hb hloc hA0
      (a := ⟨a, ha⟩) hw
    refine (h1.trans h2).trans ⟨?_, ?_⟩
    · rintro ⟨b, hbw, u, hu, hab⟩
      exact ⟨b, b.2, hbw, u, hu, hab⟩
    · rintro ⟨b, hbA, hbw, u, hu, hab⟩
      exact ⟨⟨b, hbA⟩, hbw, u, hu, hab⟩
  · intro a
    rw [hQ a, hc]
    constructor
    · intro h j
      simpa using h (Fin.cast hr j)
    · intro h j
      exact h _
  · intro a
    have h1 := isUnitIn_centerLocalization_iff F.embedding F.transcendental A hinv R0 hb hloc hA0 a
    exact ⟨fun ha hu => h1.1 hu ha, fun hu => by_contra fun ha => hu (h1.2 ha)⟩

end Desingularization.WeakFactorization.WallCharts
