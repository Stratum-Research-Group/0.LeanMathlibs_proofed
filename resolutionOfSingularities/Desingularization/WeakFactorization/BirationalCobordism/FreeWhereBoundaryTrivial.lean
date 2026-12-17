import Desingularization.WeakFactorization.BirationalCobordism.MonomialForms
import Desingularization.WeakFactorization.BirationalCobordism.ChartAdjoiningParameterQuotient
import Desingularization.WeakFactorization.BirationalCobordism.UnitOffBoundary
import Desingularization.Statements
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.CloseUpSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.IdealSheafBasicsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LocallyGeneratedIdealsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupPropertiesSupplement
import Desingularization.StatementDefinitionsSupplement
namespace Desingularization.WeakFactorization.BirationalCobordism
open Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.BallFamilies

universe u

variable {k : Type u} [Field k]

section
variable {K L : Type u} [Field K] [Algebra k K] [Field L] [Algebra k L] {F : GradedExtension k K L}
  {Y : _root_.Desingularization.LogRegularModels.Model k K} {I : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {a₀ b₀ : ℕ} {J0 Jinf : ℕ → _root_.Desingularization.LogRegularModels.IdealSheaf k K} {D : _root_.Desingularization.LogRegularModels.IdealSheaf k L}

theorem exists_ne_zero_mem_weightIdeal (hH : CobordismConditions k F Y I a₀ b₀ J0 Jinf D) {R1 : Subalgebra k K} (hR1 : R1 ∈ Y) (n c : ℕ) :
    ∃ y ∈ interpolatedIdeals J0 Jinf n c R1, y ≠ 0 := by
  have hv := hH.is_variety
  unfold _root_.Desingularization.LogRegularModels.IsNormalVariety at hv
  obtain ⟨⟨s, -, -, hsA, hYs⟩, -⟩ := hv
  have hR1' : R1 ∈ ⋃ A ∈ s, _root_.Desingularization.LogRegularModels.spec A := hYs ▸ hR1
  simp only [Set.mem_iUnion] at hR1'
  obtain ⟨A, hA, hRA⟩ := hR1'
  have hAY : _root_.Desingularization.LogRegularModels.spec A ⊆ Y := by
    rw [hYs]
    exact Set.subset_biUnion_of_mem (u := fun A => _root_.Desingularization.LogRegularModels.spec A) hA
  have hI := hH.is_ideal
  unfold _root_.Desingularization.LogRegularModels.IsCoherentIdeal at hI
  obtain ⟨S, -, -, ⟨f, hfS, hf0⟩, hIS⟩ := hI A (hsA A hA) hAY
  have hfI : f ∈ I R1 := by
    rw [hIS R1 hRA, _root_.Desingularization.LogRegularModels.spanIn]
    exact Submodule.subset_span hfS
  obtain ⟨N, hN⟩ := hH.cosupport
  have hpow : f ^ N ∈ Desingularization.SemistableReduction.BallPresentations.powIdeal I N R1 := by
    show f ^ N ∈ (((Submodule.span R1 (I R1)) ^ N : Submodule R1 K) : Set K)
    exact Submodule.pow_mem_pow _ (Submodule.subset_span hfI) N
  obtain ⟨h0, hinf⟩ := hN R1 hR1
  exact ⟨f ^ N, ⟨(ideals_zero_subset hH hR1 c).1 (h0 hpow), (ideals_zero_subset hH hR1 (n - c)).2 (hinf hpow)⟩,
    pow_ne_zero _ hf0⟩

end

section
variable {K L : Type u} [Field K] [Algebra k K] [Field L] [Algebra k L] (F : GradedExtension k K L)
  (Y : _root_.Desingularization.LogRegularModels.Model k K) (I : _root_.Desingularization.LogRegularModels.IdealSheaf k K) (a₀ b₀ : ℕ) (J0 Jinf : ℕ → _root_.Desingularization.LogRegularModels.IdealSheaf k K) (D : _root_.Desingularization.LogRegularModels.IdealSheaf k L)

theorem freeWhereBoundaryTrivial [Desingularization.PerfectBaseField k] : FreeWhereBoundaryTrivial k F Y I a₀ b₀ J0 Jinf D := by
  intro hH a ha0 han R hR hD
  obtain ⟨hRB, a₁, ha₁, a₂, ha₂, h₁a, ha₂'⟩ := hR
  have hMem := (hH.bad_locus R hRB).1 hD
  have hRbp := hH.preserves' R hRB hMem
  have hz0 : F.gradingElement ≠ 0 := parameter_ne_zero F
  have hzdeg : F.gradingElement ∈ F.homogeneousPart 1 := by
    refine (F.mem_grading_iff 1 _).2 ?_
    unfold Desingularization.SemistableReduction.BallFamilies.HasMuWeight
    exact ⟨1, by simp⟩
  by_cases hzi : F.gradingElement⁻¹ ∈ R
  · 
    have hzideg : F.gradingElement⁻¹ ∈ F.homogeneousPart (-1) := by
      refine (F.mem_grading_iff (-1) _).2 ?_
      unfold Desingularization.SemistableReduction.BallFamilies.HasMuWeight
      exact ⟨1, by simp⟩
    obtain ⟨RY, hRY, hchart, hlo⟩ := Desingularization.WeakFactorization.CobordismExistence.CobordismBlowup.mem_productWithLine_of_inv_mem F I hH.is_variety hH.is_ideal hRbp hzi
    refine ⟨F.gradingElement, hzdeg, ?_⟩
    rcases hchart with hc | hc
    · exact ⟨le_of_mem_spec hc (Algebra.subset_adjoin (Or.inr rfl)), hz0, hzi⟩
    · by_contra hnu
      have hinvnu : ¬ _root_.Desingularization.LogRegularModels.IsUnitIn R F.gradingElement⁻¹ := by
        intro hu
        exact hnu ⟨by simpa using hu.2.2, hz0, hzi⟩
      obtain ⟨-, RY1, hRY1, hlo1, g1, hg1, -, hE1⟩ := ha₁
      have ha₁lt : a₁ < a₀ + b₀ + 1 := by
        have : (a₁ : ℚ) < a₀ + b₀ + 1 := lt_of_le_of_lt h₁a han
        exact_mod_cast this
      obtain ⟨m, hm⟩ : ∃ m, a₀ + b₀ + 1 = a₁ + m + 1 := ⟨a₀ + b₀ + 1 - a₁ - 1, by omega⟩
      obtain ⟨y, hy, hy0⟩ := exists_ne_zero_mem_weightIdeal hH hRY1 (a₀ + b₀ + 1) (a₀ + b₀ + 1)
      have hmem := homogenizedGenerator_mem (i := F.embedding) (z := F.gradingElement)
        (E := interpolatedIdeals J0 Jinf (a₀ + b₀ + 1)) (n := a₀ + b₀ + 1) hRY1 hlo1 le_rfl hy
      rw [hE1, mem_span_singleton_iff_exists] at hmem
      obtain ⟨s, hs, hseq⟩ := hmem
      have hg1R : F.embedding g1 ∈ R := map_mem_of_liesOver F.embedding hlo1 (weightIdeal_subset hH hRY1 hg1)
      refine not_map_eq_mul_nonunit_of_degree_ne_zero F (σ := -1) (by norm_num) hzideg hc hinvnu hy0
        (r := s * F.embedding g1 * F.gradingElement⁻¹ ^ m) (mul_mem (mul_mem hs hg1R) (pow_mem hzi _)) ?_
      rw [hm] at hseq
      have hzp : F.gradingElement ^ (a₁ + m + 1) ≠ 0 := pow_ne_zero _ hz0
      apply mul_right_cancel₀ hzp
      rw [hseq, inv_pow]
      field_simp
      ring
  · 
    rcases hMem with h | ⟨RY, hRY, hlo, g, hg, hg0, hzg, hfg⟩
    · exact absurd h hzi
    obtain ⟨Q, hQ⟩ := exists_chart_adjoin_parameter_div F I hH.is_variety hH.is_ideal hRbp hzi hRY hlo hg hg0 hzg hfg
    have hig0 : F.embedding g ≠ 0 := (map_ne_zero F.embedding).2 hg0
    have hvdeg : F.gradingElement / F.embedding g ∈ F.homogeneousPart 1 := by
      refine (F.mem_grading_iff 1 _).2 ?_
      unfold Desingularization.SemistableReduction.BallFamilies.HasMuWeight
      exact ⟨g⁻¹, by simp [div_eq_mul_inv, mul_comm]⟩
    refine ⟨F.gradingElement / F.embedding g, hvdeg, ?_⟩
    by_contra hnu
    obtain ⟨-, RY2, hRY2, hlo2, g2, hg2, -, hE2⟩ := ha₂
    have ha₂pos : 0 < a₂ := by
      have : (0 : ℚ) < a₂ := lt_of_lt_of_le ha0 ha₂'
      exact_mod_cast this
    obtain ⟨m, rfl⟩ : ∃ m, a₂ = m + 1 := ⟨a₂ - 1, by omega⟩
    obtain ⟨y, hy, hy0⟩ := exists_ne_zero_mem_weightIdeal hH hRY2 (a₀ + b₀ + 1) 0
    have hmem := homogenizedGenerator_mem (i := F.embedding) (z := F.gradingElement)
      (E := interpolatedIdeals J0 Jinf (a₀ + b₀ + 1)) (n := a₀ + b₀ + 1) hRY2 hlo2 (Nat.zero_le _) hy
    rw [hE2, mem_span_singleton_iff_exists] at hmem
    obtain ⟨s, hs, hseq⟩ := hmem
    have hg2R : F.embedding g2 ∈ R := map_mem_of_liesOver F.embedding hlo2 (weightIdeal_subset hH hRY2 hg2)
    have hgR : F.embedding g ∈ R :=
      map_mem_of_liesOver F.embedding hlo (ideal_subset hH.is_variety hH.is_ideal hRY hg)
    refine not_map_eq_mul_nonunit_of_degree_ne_zero F (σ := 1) one_ne_zero hvdeg hQ hnu hy0
      (r := s * F.embedding g2 * (F.gradingElement / F.embedding g) ^ m * F.embedding g ^ (m + 1))
      (mul_mem (mul_mem (mul_mem hs hg2R) (pow_mem hzg _)) (pow_mem hgR _)) ?_
    rw [pow_zero, mul_one] at hseq
    rw [hseq, div_pow]
    field_simp
    ring

end

end Desingularization.WeakFactorization.BirationalCobordism
