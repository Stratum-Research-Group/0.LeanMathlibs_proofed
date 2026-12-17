import Desingularization.WeakFactorization.MonomialTowers.MonomialIdealPairs.NormalizedBlowupSnc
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
namespace Desingularization.WeakFactorization.MonomialTowers.MonomialIdealPairs
open Desingularization.SemistableReduction.BallPresentations

universe u

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]
variable [Desingularization.PerfectBaseField k] (F : BirationalAlgebraFacts k)
include F

section
variable (hP : PermissibleBlowup k) (hCC : CoordinateChart' k) {X : _root_.Desingularization.LogRegularModels.Model k K} {π : _root_.Desingularization.LogRegularModels.IdealSheaf k K} (hX : SncSpace X π)
  {ξ η : Subalgebra k K} (hξ : ξ ∈ boundaryComponents X π) (hη : η ∈ boundaryComponents X π) (hne : ξ ≠ η)
include hP hX hξ hη hne

theorem one_mem_intersectionCentre_self : (1 : K) ∈ intersectionCentre ξ η ξ ∧ (1 : K) ∈ intersectionCentre ξ η η := by
  constructor
  · apply one_mem_intersectionCentre_of_not_le
    rintro ⟨-, h⟩
    exact hne (eq_of_boundaryComponents_le F hX hξ hη h).symm
  · apply one_mem_intersectionCentre_of_not_le
    rintro ⟨h, -⟩
    exact hne (eq_of_boundaryComponents_le F hX hη hξ h)

theorem generator_isUnitIn_of_one_mem_centre {R' : Subalgebra k K} (hR' : R' ∈ _root_.Desingularization.LogRegularModels.normalizedBlowup X (intersectionCentre ξ η)) {g : K}
    (hpg : _root_.Desingularization.LogRegularModels.pullback X (intersectionCentre ξ η) R' = _root_.Desingularization.LogRegularModels.spanIn R' {g}) (hgR : g ∈ R') {θ : Subalgebra k K} (hθ : θ ∈ X)
    (h1 : (1 : K) ∈ intersectionCentre ξ η θ) (hR'θ : R' ≤ θ) : _root_.Desingularization.LogRegularModels.IsUnitIn θ g := by
  have hvar : _root_.Desingularization.LogRegularModels.IsNormalVariety X := by
    obtain ⟨h, -, -, -⟩ := hX
    exact h
  obtain ⟨R₀, hR₀, hd⟩ := exists_dominated_of_mem_normalizedBlowup hR'
  have hcoh := isCoherentIdeal_intersectionCentre F hX hξ hη
  have hgen : intersectionCentre ξ η θ = _root_.Desingularization.LogRegularModels.spanIn θ (intersectionCentre ξ η R₀) :=
    F.coherent_ideals.gen hvar hcoh hR₀ hθ (hd.1.trans hR'θ)
  have hsub : intersectionCentre ξ η R₀ ⊆ _root_.Desingularization.LogRegularModels.spanIn R' {g} := by
    rw [← hpg]
    intro f hf
    exact Submodule.subset_span ⟨R₀, hR₀, hd, hf⟩
  have h1' : (1 : K) ∈ _root_.Desingularization.LogRegularModels.spanIn θ {g} := by
    rw [hgen] at h1
    rw [← spanIn_spanIn hR'θ {g}]
    exact Submodule.span_mono hsub h1
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp h1'
  rw [Subalgebra.smul_def, smul_eq_mul] at ha
  have hg0 : g ≠ 0 := by
    rintro rfl
    simp at ha
  refine ⟨hR'θ hgR, hg0, ?_⟩
  rw [← eq_inv_of_mul_eq_one_left ha]
  exact a.2

theorem intersectionCentre_eq_span_coords {R : Subalgebra k K} (hR : R ∈ X) (Cd : _root_.Desingularization.LogRegularModels.LogCoordinates R (π R)) {i j : Fin Cd.r}
    (hi : Desingularization.SemistableReduction.SingularLocusIdeals.closureIdeal ξ R = _root_.Desingularization.LogRegularModels.spanIn R {((Cd.e i : Kˣ) : K)}) (hj : Desingularization.SemistableReduction.SingularLocusIdeals.closureIdeal η R = _root_.Desingularization.LogRegularModels.spanIn R {((Cd.e j : Kˣ) : K)}) :
    intersectionCentre ξ η R = _root_.Desingularization.LogRegularModels.spanIn R ((fun c => ((Cd.e c : Kˣ) : K)) '' ((({i, j} : Finset (Fin Cd.r))) : Set (Fin Cd.r)) ∪
      Cd.y '' ((∅ : Finset (Fin Cd.c)) : Set (Fin Cd.c))) := by
  change _root_.Desingularization.LogRegularModels.spanIn R
      (Desingularization.SemistableReduction.SingularLocusIdeals.closureIdeal ξ R ∪
        Desingularization.SemistableReduction.SingularLocusIdeals.closureIdeal η R) = _
  rw [hi, hj]
  simp only [Finset.coe_insert, Finset.coe_singleton, Finset.coe_empty, Set.image_insert_eq,
    Set.image_singleton, Set.image_empty, Set.union_empty]
  unfold _root_.Desingularization.LogRegularModels.spanIn
  congr 1
  rw [Submodule.span_union, Submodule.span_eq, Submodule.span_eq, ← Submodule.span_union,
    ← Set.insert_eq]

theorem intersectionCentre_pullback_eq {R R' : Subalgebra k K} (hR : R ∈ X) (hR' : R' ∈ _root_.Desingularization.LogRegularModels.normalizedBlowup X (intersectionCentre ξ η)) (hd : _root_.Desingularization.LogRegularModels.Dominates R' R)
    (Cd : _root_.Desingularization.LogRegularModels.LogCoordinates R (π R)) {i j : Fin Cd.r}
    (hi : Desingularization.SemistableReduction.SingularLocusIdeals.closureIdeal ξ R = _root_.Desingularization.LogRegularModels.spanIn R {((Cd.e i : Kˣ) : K)}) (hj : Desingularization.SemistableReduction.SingularLocusIdeals.closureIdeal η R = _root_.Desingularization.LogRegularModels.spanIn R {((Cd.e j : Kˣ) : K)}) :
    _root_.Desingularization.LogRegularModels.pullback X (intersectionCentre ξ η) R' = _root_.Desingularization.LogRegularModels.spanIn R' {((Cd.e i : Kˣ) : K), ((Cd.e j : Kˣ) : K)} := by
  have hvar : _root_.Desingularization.LogRegularModels.IsNormalVariety X := by
    obtain ⟨h, -, -, -⟩ := hX
    exact h
  have hYvar : _root_.Desingularization.LogRegularModels.IsNormalVariety
      (_root_.Desingularization.LogRegularModels.normalizedBlowup X (intersectionCentre ξ η)) := by
    obtain ⟨h, -, -, -⟩ := normalizedBlowup_snc F hP hX hξ hη hne
    exact h
  have hloc := isLocalSubalgebra_of_mem F.subalgebra_spectrum F.normal_variety hYvar hR'
  rw [F.coherent_ideals.pull_at hvar hR hloc hd,
    intersectionCentre_eq_span_coords F hP hX hξ hη hne hR Cd hi hj, spanIn_spanIn hd.1]
  simp only [Finset.coe_insert, Finset.coe_singleton, Finset.coe_empty, Set.image_insert_eq,
    Set.image_singleton, Set.image_empty, Set.union_empty]

include hCC in
theorem not_le_both_of_mem_normalizedBlowup {R' : Subalgebra k K} (hR' : R' ∈ _root_.Desingularization.LogRegularModels.normalizedBlowup X (intersectionCentre ξ η)) (h1 : R' ≤ ξ) (h2 : R' ≤ η) : False := by
  have hYvar : _root_.Desingularization.LogRegularModels.IsNormalVariety
      (_root_.Desingularization.LogRegularModels.normalizedBlowup X (intersectionCentre ξ η)) := by
    obtain ⟨h, -, -, -⟩ := normalizedBlowup_snc F hP hX hξ hη hne
    exact h
  have hloc := isLocalSubalgebra_of_mem F.subalgebra_spectrum F.normal_variety hYvar hR'
  obtain ⟨R₀, hR₀, hd⟩ := exists_dominated_of_mem_normalizedBlowup hR'
  have hR₀ξ : R₀ ≤ ξ := hd.1.trans h1
  have hR₀η : R₀ ≤ η := hd.1.trans h2
  obtain ⟨Cd, hCd⟩ : ∃ Cd : _root_.Desingularization.LogRegularModels.LogCoordinates R₀ (π R₀), SncCoordinates Cd := by
    obtain ⟨-, -, -, h⟩ := hX
    obtain ⟨C, hC⟩ := h R₀ hR₀
    exact ⟨C, hC⟩
  obtain ⟨i, hi, -, -⟩ := exists_log_coordinate_of_component F hX hR₀ Cd hCd hξ hR₀ξ
  obtain ⟨j, hj, -, -⟩ := exists_log_coordinate_of_component F hX hR₀ Cd hCd hη hR₀η
  have hperm := permissible_intersectionCentre F hX hξ hη hne
  have hC₀ := intersectionCentre_eq_span_coords F hP hX hξ hη hne hR₀ Cd hi hj
  obtain ⟨Cd', g, i₀, ζ, fe, fy, ue, uy, -, hpg, -⟩ :=
    hCC K X π (intersectionCentre ξ η) R₀ R' Cd {i, j} ∅ hX hperm hR₀ hCd (Or.inl ⟨i, by simp⟩) hC₀ hR' hd
  have hsubR : _root_.Desingularization.LogRegularModels.pullback X (intersectionCentre ξ η) R' ⊆ R' := by
    apply spanIn_subset
    rintro f ⟨R₁, -, hd₁, hf⟩
    exact hd₁.1 (intersectionCentre_subset ξ η R₁ hf)
  have hgR' : g ∈ R' := hsubR (by rw [hpg]; exact Submodule.subset_span rfl)
  have hgξ := generator_isUnitIn_of_one_mem_centre F hP hX hξ hη hne hR' hpg hgR' hξ.1
    (one_mem_intersectionCentre_self F hP hX hξ hη hne).1 h1
  have hgη := generator_isUnitIn_of_one_mem_centre F hP hX hξ hη hne hR' hpg hgR' hη.1
    (one_mem_intersectionCentre_self F hP hX hξ hη hne).2 h2
  rw [intersectionCentre_pullback_eq F hP hX hξ hη hne hR₀ hR' hd Cd hi hj] at hpg
  have hei : ((Cd.e i : Kˣ) : K) ∈ _root_.Desingularization.LogRegularModels.spanIn R' {g} := by
    rw [← hpg]; exact Submodule.subset_span (by simp)
  have hej : ((Cd.e j : Kˣ) : K) ∈ _root_.Desingularization.LogRegularModels.spanIn R' {g} := by
    rw [← hpg]; exact Submodule.subset_span (by simp)
  have hg : g ∈ _root_.Desingularization.LogRegularModels.spanIn R' {((Cd.e i : Kˣ) : K), ((Cd.e j : Kˣ) : K)} := by
    rw [hpg]; exact Submodule.subset_span rfl
  obtain ⟨s, hs⟩ := Submodule.mem_span_singleton.mp hei
  obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp hej
  obtain ⟨a, b, hab⟩ := Submodule.mem_span_pair.mp hg
  rw [Subalgebra.smul_def, smul_eq_mul] at hs ht
  rw [Subalgebra.smul_def, smul_eq_mul, Subalgebra.smul_def, smul_eq_mul] at hab
  
  have hnu : ∀ {θ : Subalgebra k K} {c : Fin Cd.r}, R₀ ≤ θ →
      Desingularization.SemistableReduction.SingularLocusIdeals.closureIdeal θ R₀ =
        _root_.Desingularization.LogRegularModels.spanIn R₀ {((Cd.e c : Kˣ) : K)} →
      ¬ _root_.Desingularization.LogRegularModels.IsUnitIn θ ((Cd.e c : Kˣ) : K) := by
    intro θ c hle hc
    have hmem : ((Cd.e c : Kˣ) : K) ∈ Desingularization.SemistableReduction.SingularLocusIdeals.closureIdeal θ R₀ := by
      rw [hc]; exact Submodule.subset_span rfl
    obtain ⟨-, hmem⟩ := hmem
    obtain ⟨-, hnot⟩ := hmem hle
    exact hnot
  
  have hcof : ∀ {θ : Subalgebra k K} {x : K} (u : R'), R' ≤ θ → _root_.Desingularization.LogRegularModels.IsUnitIn θ g →
      (u : K) * g = x → ¬ _root_.Desingularization.LogRegularModels.IsUnitIn θ x →
      ¬ _root_.Desingularization.LogRegularModels.IsUnitIn R' (u : K) := by
    intro θ x u hle hgθ hx hnx hu
    apply hnx
    rw [← hx]
    refine ⟨θ.mul_mem (hle hu.1) hgθ.1, mul_ne_zero hu.2.1 hgθ.2.1, ?_⟩
    rw [mul_inv]
    exact θ.mul_mem (hle hu.2.2) hgθ.2.2
  have hs' := hcof s h1 hgξ hs (hnu hR₀ξ hi)
  have ht' := hcof t h2 hgη ht (hnu hR₀η hj)
  
  have hmul : ∀ (x y : R'), ¬ _root_.Desingularization.LogRegularModels.IsUnitIn R' (y : K) →
      ¬ _root_.Desingularization.LogRegularModels.IsUnitIn R' ((x : K) * y) := by
    intro x y hy hxy
    have hx0 : (x : K) ≠ 0 := left_ne_zero_of_mul hxy.2.1
    have hy0 : (y : K) ≠ 0 := right_ne_zero_of_mul hxy.2.1
    apply hy
    refine ⟨y.2, hy0, ?_⟩
    have : (y : K)⁻¹ = (x : K) * ((x : K) * y)⁻¹ := by
      rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ hx0, one_mul]
    rw [this]
    exact R'.mul_mem x.2 hxy.2.2
  have hsum : (a : K) * s + (b : K) * t = 1 := by
    have hg0 : g ≠ 0 := hgξ.2.1
    apply mul_right_cancel₀ hg0
    rw [one_mul, add_mul, mul_assoc, mul_assoc, hs, ht, hab]
  rcases hloc ((a : K) * s) (R'.mul_mem a.2 s.2) with h | h
  · exact hmul a s hs' h
  · rw [← hsum, add_sub_cancel_left] at h
    exact hmul b t ht' h

end
end
end Desingularization.WeakFactorization.MonomialTowers.MonomialIdealPairs
