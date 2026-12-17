import Mathlib
import Foliation.Curves.GlobalStep.ModelsAndDeltaDivisor
import Foliation.Curves.GlobalStep.ZariskiModelSpaces

namespace Foliation.Curves.GlobalStep
open Desingularization.LogRegularModels Compat.Torification Desingularization.SemistableReduction.BirationalAlgebra Compat.Algebra Statement.CompleteModels

universe u

theorem mem_base_of_not_mem_preimageNonGoodLocus {k K : Type u} [Field k] [CharZero k] [Field K] [Algebra k K]
    (D : Derivation k K K) (X W : Model k K) (hXv : IsNormalVariety X)
    (hZ3 : ∀ R ∈ X, (¬ InLogCanonicalLocus k D R ↔ (1 : K) ∉ nonGoodLocusIdeal D X R)) (hW : IsPrincipalizingBlowupModel D X W)
    (E : Subalgebra k K) (hE : E ∈ W) (hEZ : E ∉ preimageNonGoodLocus D X W) : E ∈ X ∧ InLogCanonicalLocus k D E := by
  have := perfectBaseField_of_charZero' k
  obtain ⟨J, hJ, hcos, rfl, -⟩ := hW
  obtain ⟨R₁, hR₁, j, hj, hj0, A₁, hA₁, hEA₁, hdom⟩ := hE
  have hlc : InLogCanonicalLocus k D R₁ := by
    by_contra h; exact hEZ ⟨⟨R₁, hR₁, j, hj, hj0, A₁, hA₁, hEA₁, hdom⟩, R₁, hR₁, hdom, h⟩
  have hopen : IsOpenSubspace X X := ⟨subset_rfl, fun R hR => (ChartProperties.normalVarietyProperties k).pt hXv hR⟩
  have h1 : (1 : K) ∈ nonGoodLocusIdeal D X R₁ := by
    by_contra h; exact ((hZ3 R₁ hR₁).2 h) hlc
  obtain ⟨-, n, hn⟩ := hcos R₁ hR₁ h1
  rw [one_pow] at hn
  obtain ⟨hJO, hsp, -⟩ := (ChartProperties.idealSheafAxioms k).at_pt hopen hJ hR₁
  have h1J : (1 : K) ∈ J R₁ := by rw [← hsp]; exact hn
  have hR₁W : R₁ ∈ normalizedBlowup X J := by
    refine ((ChartProperties.normalizedBlowupChartDescription k).of_princ hXv hJ hR₁).2 ⟨1, Set.Subset.antisymm (fun x hx => ?_) ?_⟩
    · have hxO : x ∈ R₁ := hJO hx
      exact Submodule.mem_span_singleton.2 ⟨⟨x, hxO⟩, by simp [Subalgebra.smul_def]⟩
    · rw [← hsp]; exact Submodule.span_mono (Set.singleton_subset_iff.2 h1J)
  have hEW : E ∈ normalizedBlowup X J := ⟨R₁, hR₁, j, hj, hj0, A₁, hA₁, hEA₁, hdom⟩
  have hWv := ((ChartProperties.normalizedBlowupChartDescription k).var hXv hJ).1
  obtain ⟨A, hA, hRA, -⟩ := (ChartProperties.normalVarietyProperties k).pt hWv hEW
  have hloc : IsLocalSubalgebra E := ((ChartProperties.subalgebraSpectrumProperties k).pt ⟨A, hA, hRA⟩).1
  obtain ⟨V, hV, hVd⟩ := (ChartProperties.subalgebraSpectrumProperties k).val_ex hloc
  have heq : E = R₁ := hWv.2 E hEW R₁ hR₁W V hV hVd (Localizations.dominates_trans hVd hdom)
  subst heq
  exact ⟨hR₁, hlc⟩

end Foliation.Curves.GlobalStep
