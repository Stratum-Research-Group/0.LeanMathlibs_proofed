import Desingularization.WeakFactorization.ChamberResolution.WeightsAndInvertedCones
import Desingularization.Statements
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.CloseUpSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.IdealSheafBasicsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LocallyGeneratedIdealsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupPropertiesSupplement
import Desingularization.StatementDefinitionsSupplement
namespace Desingularization.WeakFactorization.ChamberResolution
open Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.BirationalAlgebra Desingularization.WeakFactorization.WeightedModels

universe u

noncomputable def puncturedInterval (N : ℕ) : Finset ℤ := (Finset.Ioo (-(N : ℤ)) N).erase 0

theorem insert_zero_puncturedInterval_eq_Ioo {N : ℕ} (hN : 0 < N) : Finset.Ioo (-(N : ℤ)) N = insert 0 (puncturedInterval N) := by
  unfold puncturedInterval
  rw [Finset.insert_erase]
  rw [Finset.mem_Ioo]
  constructor <;> omega

theorem zero_not_mem_puncturedInterval (N : ℕ) : (0 : ℤ) ∉ puncturedInterval N := by
  unfold puncturedInterval
  simp

theorem sum_Ioo_neg_eq_zero (N : ℕ) : ∑ l ∈ Finset.Ioo (-(N : ℤ)) N, l = 0 := by
  have hneg : ∑ l ∈ Finset.Ioo (-(N : ℤ)) N, l = ∑ l ∈ Finset.Ioo (-(N : ℤ)) N, (-l) := by
    refine Finset.sum_nbij' (fun l => -l) (fun l => -l) ?_ ?_ ?_ ?_ ?_
    · intro l hl
      simp only [Finset.mem_Ioo] at hl ⊢
      omega
    · intro l hl
      simp only [Finset.mem_Ioo] at hl ⊢
      omega
    · intro l _
      simp
    · intro l _
      simp
    · intro l _
      simp
  rw [Finset.sum_neg_distrib] at hneg
  linarith

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem sum_mem_invertedCone (Ch : ToricChart k K) {Inv : Finset (Fin Ch.dim)} (S : Finset ℤ) (g : ℤ → (Fin Ch.dim → ℤ))
    (hg : ∀ l ∈ S, g l ∈ Ch.invertedCone Inv) : ∑ l ∈ S, g l ∈ Ch.invertedCone Inv := by
  refine Finset.sum_induction g (· ∈ Ch.invertedCone Inv) (fun a b ha hb => add_mem_invertedCone Ch ha hb) ?_ hg
  show (0 : Fin Ch.dim → ℤ) ∈ Ch.invertedCone Inv
  intro j _ _
  simp

theorem weight_sum (Ch : ToricChart k K) (S : Finset ℤ) (g : ℤ → (Fin Ch.dim → ℤ)) :
    Ch.weight (∑ l ∈ S, g l) = ∑ l ∈ S, Ch.weight (g l) := by
  show Ch.weightHom (∑ l ∈ S, g l) = ∑ l ∈ S, Ch.weightHom (g l)
  exact map_sum Ch.weightHom g S

theorem cone_subset_invertedCone (Ch : ToricChart k K) (Inv : Finset (Fin Ch.dim)) : Ch.exponentCone ⊆ Ch.invertedCone Inv := by
  intro m hm j hj _
  exact hm j hj

end

section
variable {k K L : Type u} [Field k] [Field K] [Algebra k K] [Field L] [Algebra k L]

noncomputable def chamberIdeal (F : GradedExtension k K L) (C : Chamber F) : _root_.Desingularization.LogRegularModels.IdealSheaf k K := Desingularization.SemistableReduction.BallPresentations.mulIdeal (chamberBoundaryIdeal F C) (idealProduct (weightIdeal F C.charts) (puncturedInterval (chamberPeriod F C)))

variable {F : GradedExtension k K L} {C : Chamber F} {Ch : ToricChart k K} {R1 : Subalgebra k K} {Inv : Finset (Fin Ch.dim)}

theorem IsChamberChartPoint.one_mem_weightZeroSpan [Desingularization.PerfectBaseField k] (h : IsChamberChartPoint F C Ch R1 Inv) :
    (1 : K) ∈ _root_.Desingularization.LogRegularModels.spanIn R1 (Ch.monomial '' {m | m ∈ Ch.invertedCone Inv ∧ Ch.weight m = 0}) ∧
      _root_.Desingularization.LogRegularModels.spanIn R1 (Ch.monomial '' {m | m ∈ Ch.invertedCone Inv ∧ Ch.weight m = 0}) ⊆ R1 := by
  have hz : (0 : Fin Ch.dim → ℤ) ∈ {m | m ∈ Ch.invertedCone Inv ∧ Ch.weight m = 0} := by
    show (0 : Fin Ch.dim → ℤ) ∈ Ch.invertedCone Inv ∧ Ch.weight 0 = 0
    refine ⟨?_, ?_⟩
    · intro j _ _
      simp
    · simp [ToricChart.weight]
  have hm0 : Ch.monomial 0 = 1 := by
    simp [ToricChart.monomial]
  have h1 : (1 : K) ∈ Ch.monomial '' {m | m ∈ Ch.invertedCone Inv ∧ Ch.weight m = 0} := ⟨0, hz, hm0⟩
  refine ⟨Submodule.subset_span h1, ?_⟩
  intro x hx
  have hle : Submodule.span R1 (Ch.monomial '' {m | m ∈ Ch.invertedCone Inv ∧ Ch.weight m = 0}) ≤ (1 : Submodule R1 K) := by
    apply Submodule.span_le.2
    rw [coe_one_submodule]
    rintro _ ⟨m, hm, rfl⟩
    obtain ⟨hmc, hmw⟩ := hm
    exact h.monomial_mem hmc hmw
  have hx' := hle hx
  rwa [← SetLike.mem_coe, coe_one_submodule] at hx'

theorem IsChamberChartPoint.gradedProduct_Ioo_eq [Desingularization.PerfectBaseField k] (h : IsChamberChartPoint F C Ch R1 Inv) {N : ℕ} (hN : 0 < N) :
    idealProduct (fun l R' => _root_.Desingularization.LogRegularModels.spanIn R' (Ch.monomial '' {m | m ∈ Ch.invertedCone Inv ∧ Ch.weight m = l})) (Finset.Ioo (-(N : ℤ)) N) R1 =
      idealProduct (Desingularization.WeakFactorization.weightIdeal F C.charts) (puncturedInterval N) R1 := by
  rw [insert_zero_puncturedInterval_eq_Ioo hN, degreeIdealProd_insert_of_one_mem (zero_not_mem_puncturedInterval N)]
  · exact degreeIdealProd_congr (fun l _ => (h.degreeIdeals_eq l).symm)
  · exact h.one_mem_weightZeroSpan.1
  · exact h.one_mem_weightZeroSpan.2

theorem IsChamberChartPoint.image_prodSet_subset (h : IsChamberChartPoint F C Ch R1 Inv) (N : ℕ) :
    Ch.monomial '' Ch.weightProductExponents (Ch.invertedCone Inv) (Finset.Ioo (-(N : ℤ)) N) ⊆ R1 := by
  rintro x ⟨m, hm, rfl⟩
  obtain ⟨g, hg, rfl⟩ := hm
  refine h.monomial_mem (sum_mem_invertedCone Ch _ g (fun l hl => (hg l hl).1)) ?_
  rw [weight_sum, Finset.sum_congr rfl (fun l hl => (hg l hl).2)]
  exact sum_Ioo_neg_eq_zero N

theorem IsChamberChartPoint.span_image_prodSet [Desingularization.PerfectBaseField k] (h : IsChamberChartPoint F C Ch R1 Inv) {N : ℕ} (hN : 0 < N) :
    _root_.Desingularization.LogRegularModels.spanIn R1 (Ch.monomial '' Ch.weightProductExponents (Ch.invertedCone Inv) (Finset.Ioo (-(N : ℤ)) N)) = idealProduct (Desingularization.WeakFactorization.weightIdeal F C.charts) (puncturedInterval N) R1 := by
  rw [span_image_monomial_prodSet Ch]
  exact h.gradedProduct_Ioo_eq hN

private theorem spanIn_eq_singleton_of_subset_of_mem_aux {R : Subalgebra k K} {X : Set K} {t : K}
    (hX : X ⊆ _root_.Desingularization.LogRegularModels.spanIn R {t}) (ht : t ∈ X) :
    _root_.Desingularization.LogRegularModels.spanIn R X = _root_.Desingularization.LogRegularModels.spanIn R {t} := by
  unfold _root_.Desingularization.LogRegularModels.spanIn at hX ⊢
  congr 1
  exact le_antisymm (Submodule.span_le.2 hX) (Submodule.span_le.2 (Set.singleton_subset_iff.2 (Submodule.subset_span ht)))

theorem exists_principal_generators [Desingularization.PerfectBaseField k] (hIdl : _root_.Desingularization.LogRegularModels.IsCoherentIdeal C.space (idealProduct (weightIdeal F C.charts) (puncturedInterval (chamberPeriod F C)))) {R : Subalgebra k K}
    (hR : R ∈ chamberModel F C (chamberPeriod F C)) (hR1 : R1 ∈ C.space) (hd : _root_.Desingularization.LogRegularModels.Dominates R R1) (h : IsChamberChartPoint F C Ch R1 Inv) :
    ∃ g : ℤ → (Fin Ch.dim → ℤ), g 0 = 0 ∧ ∀ l ∈ Finset.Ioo (-(chamberPeriod F C : ℤ)) (chamberPeriod F C), g l ∈ Ch.invertedCone Inv ∧
      Ch.weight (g l) = l ∧ _root_.Desingularization.LogRegularModels.spanIn R (Ch.monomial '' {m | m ∈ Ch.invertedCone Inv ∧ Ch.weight m = l}) = _root_.Desingularization.LogRegularModels.spanIn R {Ch.monomial (g l)} := by
  classical
  have hR2 : R ∈ _root_.Desingularization.LogRegularModels.normalizedBlowup C.space
      (idealProduct (weightIdeal F C.charts) (puncturedInterval (chamberPeriod F C))) := hR
  have hloc := (Desingularization.WeakFactorization.WeightedModels.isLocal_and_dominates_of_mem_normalized_blowup hR2).1
  have hR3 := Desingularization.WeakFactorization.WeightedModels.mem_normalized_blowup_of_dominates
    (J' := idealProduct (weightIdeal F C.charts) (puncturedInterval (chamberPeriod F C))) C.isVariety_space hR2 hR1 hd rfl
  unfold _root_.Desingularization.LogRegularModels.normalizedBlowup at hR3
  obtain ⟨R0, hR0, j, hj, hj0, A, hA, hRA, -⟩ := hR3
  rw [Set.mem_singleton_iff] at hR0
  rw [hR0] at hj hA
  have hAR : A ≤ R := Desingularization.SemistableReduction.BirationalAlgebra.AwaySubalgebras.le_of_mem_spec hRA
  have hsub : idealProduct (weightIdeal F C.charts) (puncturedInterval (chamberPeriod F C)) R1 ⊆ _root_.Desingularization.LogRegularModels.spanIn R {j} := by
    intro f hf
    have hfA : f / j ∈ A := by
      rw [hA]
      exact Desingularization.SemistableReduction.BirationalAlgebra.NormalizedBlowupChartDescription.le_normalize _
        (Algebra.subset_adjoin (Set.mem_union_right _ ⟨f, hf, rfl⟩))
    exact Desingularization.SemistableReduction.BallFamilies.TorificationBlowupPreservesGood.mem_spanIn_singleton.2
      ⟨f / j, hAR hfA, (div_mul_cancel₀ f hj0).symm⟩
  have hprin := spanIn_eq_singleton_of_subset_of_mem_aux hsub hj
  have hgen : ∀ l ∈ puncturedInterval (chamberPeriod F C), ∃ m, m ∈ Ch.invertedCone Inv ∧ Ch.weight m = l ∧
      _root_.Desingularization.LogRegularModels.spanIn R (Ch.monomial '' {m | m ∈ Ch.invertedCone Inv ∧ Ch.weight m = l}) = _root_.Desingularization.LogRegularModels.spanIn R {Ch.monomial m} := by
    intro l hl
    obtain ⟨y, hy0, hy⟩ := Desingularization.WeakFactorization.WeightedModels.factor_principal_of_product_principal hd.1 hloc
      (weightIdeal F C.charts) (puncturedInterval (chamberPeriod F C)) hj0 hprin hl
    rw [h.degreeIdeals_eq l,
      Desingularization.SemistableReduction.BirationalAlgebra.NormalizedBlowupChartDescription.spanIn_spanIn hd.1] at hy
    obtain ⟨t, ht, -, hteq⟩ :=
      Desingularization.SemistableReduction.BirationalAlgebra.AwaySubalgebras.exists_generator_mem_of_spanIn_eq_singleton hloc hy0 hy
    obtain ⟨m, hm, rfl⟩ := ht
    obtain ⟨hmc, hmw⟩ := hm
    exact ⟨m, hmc, hmw, hteq⟩
  choose! g0 hg0 using hgen
  refine ⟨fun l => if l = 0 then 0 else g0 l, by simp, ?_⟩
  intro l hl
  by_cases hl0 : l = 0
  · subst hl0
    simp only [if_true]
    have hz : (0 : Fin Ch.dim → ℤ) ∈ Ch.invertedCone Inv := by
      intro j _ _
      simp
    have hw0 : Ch.weight 0 = 0 := by
      simp [ToricChart.weight]
    have hm0 : Ch.monomial 0 = 1 := by
      simp [ToricChart.monomial]
    refine ⟨hz, hw0, ?_⟩
    apply spanIn_eq_singleton_of_subset_of_mem_aux
    · rintro x ⟨m, hm, rfl⟩
      obtain ⟨hmc, hmw⟩ := hm
      exact Desingularization.SemistableReduction.BallFamilies.TorificationBlowupPreservesGood.mem_spanIn_singleton.2
        ⟨Ch.monomial m, hd.1 (h.monomial_mem hmc hmw), by rw [hm0, mul_one]⟩
    · exact ⟨0, ⟨hz, hw0⟩, rfl⟩
  · have hlp : l ∈ puncturedInterval (chamberPeriod F C) := Finset.mem_erase.2 ⟨hl0, hl⟩
    simp only [hl0, if_false]
    exact hg0 l hlp

end

end Desingularization.WeakFactorization.ChamberResolution
