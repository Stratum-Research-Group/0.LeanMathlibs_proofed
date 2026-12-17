import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.ChartAxiomsOfFrobeniusLiftBase
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.ToricChartAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.AwayNormalization
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.ChartAxioms
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ToroidalChartNeighborhood Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.CubeMonoid Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.MonoidSaturation
open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.LogRegularNeighborhood (IsLogRegularOfLogBlowupPointOfToricChartBaseChange)
universe u

theorem isLogRegular_logBlowupPoint_of_goodChart (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] : IsLogRegularOfLogBlowupPointOfToricChartBaseChange Λ := by
  intro p _ κ _ _ red ee m sb t ph hW hB hE hG hToricBaseChange
  intro K _ _ _ π A R S p' hp hpu hA hR hT hpπ htπ hgood _ h2 h3 hpr C q n hq hS
  obtain rfl := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.ToricChartStructure.eq_of_prime_of_not_isUnit_natCast hW hp hpu
  set X : Set K := (fun i => LocalToricChart.monomial C.e (q i - q 0)) '' Set.Iic n with hX
  have hRS : R ≤ S := fun x hx => (hB.spec_iff.1 hS).2.1 (le_normalization _ (Algebra.subset_adjoin (Or.inl hx)))
  by_cases h1 : (1 : K) ∈ π R
  · have hC0 := eq_zero_of_mem_monoid_of_one_mem_spanIn C (Submodule.subset_span h1)
    have hXR : X ⊆ R := by
      rintro x ⟨i, -, rfl⟩
      show LocalToricChart.monomial C.e (q i - q 0) ∈ R
      rw [hC0 _ (hq i), hC0 _ (hq 0), sub_zero]
      show unitMonomial C.e 0 ∈ R
      rw [unitMonomial_zero]
      exact R.one_mem
    have hadj : Algebra.adjoin Λ ((R : Set K) ∪ X) = R :=
      le_antisymm (Algebra.adjoin_le (Set.union_subset subset_rfl hXR))
        (fun x hx => Algebra.subset_adjoin (Or.inl hx))
    rw [hadj, ToricResolution.OrderLattice.normalization_eq_self_of_isChartPoint hB ⟨A, hA, hR⟩] at hS
    exact hgood S (hB.trans hR hS)
  · obtain ⟨T0, hT0f, hg⟩ := hT
    obtain ⟨s, hsA, hsU, α, ⟨T, -⟩, hprin⟩ :=
      hE p' κ red ee m sb t ph hW K π A R T0 hpu hA hR hT0f hg hpπ htπ h1 hpr C
    obtain ⟨hA₁, hspec⟩ := hB.away_chart hA hsA hsU.2.1
    have hRs : R ∈ spec (away A s) := by
      rw [hspec]
      exact ⟨hR, hsU⟩
    have hloc : IsLocalizationOf (away A s) R := (hB.spec_iff.1 hRs).2
    have hmem : ∀ a ∈ C.Q, unitMonomial C.e a ∈ away A s := fun a ha => T.emem a ha
    set Γ : Set (Fin C.r → ℤ) := q '' Set.Iic n with hΓ
    set Q'' := AddSubmonoid.closure ((C.Q : Set (Fin C.r → ℤ)) ∪ (fun g => g - q 0) '' Γ) with hQ''
    have hQQ'' : C.Q ≤ Q'' := fun x hx => AddSubmonoid.subset_closure (Or.inl hx)
    have hQM : C.Q ≤ Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.MonoidSaturation.saturation Q'' := hQQ''.trans (Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.MonoidSaturation.le_saturation Q'')
    have hMfg : (Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.MonoidSaturation.saturation Q'').FG := Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.MonoidSaturation.fg_saturation Q'' (fg_closure_union_of_finite C.fg (((Set.finite_Iic n).image _).image _))
    set A' := Algebra.adjoin Λ (((away A s : Subalgebra Λ K) : Set K) ∪ {f | ∃ a ∈ Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.MonoidSaturation.saturation Q'', f = unitMonomial C.e a})
      with hA'
    obtain ⟨-, hT', hnorm⟩ := hToricBaseChange p' κ red ee m sb t ph hW K (away A s) C.Q C.e α hpu hA₁ T 0 K
      (Fin.elim0 : Fin 0 → Kˣ)
      (algebraicIndependent_empty_type)
      (by
        rw [eq_top_iff]
        intro x _
        simpa using IntermediateField.algebraMap_mem (IntermediateField.adjoin K (Set.range fun i : Fin 0 =>
          ((Fin.elim0 i : Kˣ) : K))) x)
      (Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.MonoidSaturation.saturation Q'') ⟨hMfg, Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.MonoidSaturation.mem_saturation_of_nsmul_mem _, closure_eq_top_of_le C.gen hQM⟩ (fun x hx => by rw [fin_append_zero]; exact hQM hx)
      (by rw [fin_append_zero]; exact isInterior_of_le C.gen hQM T.αint.1 T.αint.2)
      C.e (by rw [fin_append_zero, units_map_algebraMap_self]) A' (by rw [coe_mapToExtensionField_self]; rfl)
    rw [fin_append_zero] at hT'
    obtain ⟨T'⟩ := hT'
    have hA'eq := hnorm Q'' (Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.MonoidSaturation.le_saturation Q'') (fun x hx => Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.MonoidSaturation.mem_saturation.1 hx)
    rw [coe_mapToExtensionField_self] at hA'eq
    have hXeq : X = (fun f => f / unitMonomial C.e (q 0)) '' (unitMonomial C.e '' Γ) := by
      rw [hX, hΓ, Set.image_image, Set.image_image]
      exact Set.image_congr (fun i _ => unitMonomial_sub C.e (q i) (q 0))
    have hA'eq2 : A' = normalization (Algebra.adjoin Λ (((away A s : Subalgebra Λ K) : Set K) ∪ X)) := by
      rw [hA'eq, hXeq, adjoin_union_div_unitMonomial_eq hmem Γ (q 0)]
      rfl
    have hSA' : S ∈ spec A' := by
      rw [hA'eq2]
      exact mem_spec_normalization_adjoin_of_isLocalizationOf hB hloc X hS
    have hA'S : A' ≤ S := (hB.spec_iff.1 hSA').2.1
    have hαS : unitMonomial C.e α ∈ S := hA'S (Algebra.subset_adjoin (Or.inl (hmem α T.αint.1)))
    by_cases hU : IsUnitIn S (unitMonomial C.e α)
    · have hle := adjoin_unitMonomial_le_away hB hmem C.gen T.αint (Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.MonoidSaturation.saturation Q'' : Set (Fin C.r → ℤ))
      have hB' : away (away A s) (unitMonomial C.e α) ≤ S := by
        refine Algebra.adjoin_le ?_
        rintro x (hx | rfl)
        · exact hRS ((hB.spec_iff.1 hRs).2.1 hx)
        · exact hU.2.2
      have hS2 := hB.mid hSA' hle hB'
      obtain ⟨-, hsp2⟩ := hB.away_chart hA₁ (hmem α T.αint.1) (unitMonomial_ne_zero _ _)
      rw [hsp2] at hS2
      have hS3 := hS2.1
      rw [hspec] at hS3
      exact hgood S hS3.1
    · have hnon : unitMonomial C.e α ∈ nonUnitsIn S := ⟨hαS, hU⟩
      obtain ⟨C'', -⟩ := hG p' κ red ee m sb t ph hW K (fun _ => ({unitMonomial C.e α} : Set K)) A' (Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.MonoidSaturation.saturation Q'') C.e α hpu T'
        (fun R' _ => rfl) S hSA' hnon
      have hπR : π R = spanIn R {unitMonomial C.e α} := hprin R hRs
      have hαπS : unitMonomial C.e α ∈ π S := h2 _ (by
        have h := (Submodule.subset_span rfl : unitMonomial C.e α ∈ (Submodule.span R {unitMonomial C.e α} : Set K))
        have h' : unitMonomial C.e α ∈ spanIn R {unitMonomial C.e α} := h
        rw [← hπR] at h'
        exact h')
      have hsub : π S ⊆ spanIn S {unitMonomial C.e α} := by
        intro x hx
        have hx' := h3 hx
        unfold spanIn at hx' ⊢
        rw [SetLike.mem_coe] at hx' ⊢
        refine (Submodule.span_le.2 ?_) hx'
        intro y hy
        rw [hπR] at hy
        exact mem_span_of_le hRS _ hy
      have hrad : radicalIn S {unitMonomial C.e α} = radicalIn S (π S) := by
        ext f
        constructor
        · rintro ⟨hf, m, hm⟩
          refine ⟨hf, m, ?_⟩
          unfold spanIn at hm ⊢
          rw [SetLike.mem_coe] at hm ⊢
          exact Submodule.span_mono (Set.singleton_subset_iff.2 hαπS) hm
        · rintro ⟨hf, m, hm⟩
          refine ⟨hf, m, ?_⟩
          unfold spanIn at hm ⊢
          rw [SetLike.mem_coe] at hm ⊢
          exact (Submodule.span_le.2 hsub) hm
      exact ⟨SncPrincipalization.logCoordOfRadicalEq (Set.singleton_subset_iff.2 hαS) hrad C''⟩

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.ChartAxioms
