import Desingularization.WeakFactorization.BarycentricBlowups.LaurentMonomials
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
import Desingularization.SemistableReduction.LogChartAlgebra.ToricResolutionSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupPropertiesSupplement
import Desingularization.StatementDefinitionsSupplement
namespace Desingularization.WeakFactorization.StratumCharts
open Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution Desingularization.WeakFactorization.MonomialTowers.MonomialIdealPairs Desingularization.WeakFactorization.BarycentricBlowups

universe u

section
variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k] (F : BirationalAlgebraFacts k) {K : Type u} [Field K] [Algebra k K]
include F

theorem stratum_blowup_chart_data {X : _root_.Desingularization.LogRegularModels.Model k K} {π₀ : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {V : _root_.Desingularization.LogRegularModels.Model k K} (hG : Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.IsGoodModelOver X π₀ V)
    (hsnc : ∀ R ∈ V, _root_.Desingularization.LogRegularModels.IsRegularWithNormalCrossings (_root_.Desingularization.LogRegularModels.pullback X π₀) R) {η : Subalgebra k K} (hηV : η ∈ V) (hη : Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.IsStratumPoint (_root_.Desingularization.LogRegularModels.pullback X π₀) η)
    (h2 : 2 ≤ (Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.components V (_root_.Desingularization.LogRegularModels.pullback X π₀) η).ncard) {R : Subalgebra k K} (hR : R ∈ V) (hRη : R ≤ η)
    {ρ : Subalgebra k K} (hρ : ρ ∈ _root_.Desingularization.LogRegularModels.normalizedBlowup V (Desingularization.SemistableReduction.SingularLocusIdeals.closureIdeal η)) (hd : _root_.Desingularization.LogRegularModels.Dominates ρ R)
    (Cd : _root_.Desingularization.LogRegularModels.LogCoordinates R (_root_.Desingularization.LogRegularModels.pullback X π₀ R)) (hCd : Desingularization.SemistableReduction.SingularLocusIdeals.IsSncLogCoord Cd) (T : Finset (Fin Cd.r))
    (hTc : T.card = (Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.components V (_root_.Desingularization.LogRegularModels.pullback X π₀) η).ncard) (hT : ∀ i, i ∈ T ↔ ¬ _root_.Desingularization.LogRegularModels.IsUnitIn η (Cd.e i : K)) :
    ∃ ρV ∈ V, R ≤ ρV ∧ ρ ≤ ρV ∧ Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.IsStratumPoint (_root_.Desingularization.LogRegularModels.pullback X π₀) ρV ∧ ∃ ξ' : Subalgebra k K, ξ' ∉ V ∧
      Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.components (_root_.Desingularization.LogRegularModels.normalizedBlowup V (Desingularization.SemistableReduction.SingularLocusIdeals.closureIdeal η)) (_root_.Desingularization.LogRegularModels.pullback X π₀) ρ = insert ξ' (Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.components V (_root_.Desingularization.LogRegularModels.pullback X π₀) ρV) ∧
      (∀ i, Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.ord (_root_.Desingularization.LogRegularModels.pullback X π₀) ξ' (Cd.e i : K) = if i ∈ T then 1 else 0) ∧
      (∀ ζ ∈ Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.components V (_root_.Desingularization.LogRegularModels.pullback X π₀) ρV, ∃ i, ∀ c, Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.ord (_root_.Desingularization.LogRegularModels.pullback X π₀) ζ (Cd.e c : K) = if c = i then 1 else 0) ∧
      (∀ ζ ∈ Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.components V (_root_.Desingularization.LogRegularModels.pullback X π₀) ρV, ∀ ζ₂ ∈ Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.components V (_root_.Desingularization.LogRegularModels.pullback X π₀) ρV, ∀ i,
        Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.ord (_root_.Desingularization.LogRegularModels.pullback X π₀) ζ (Cd.e i : K) = 1 → Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.ord (_root_.Desingularization.LogRegularModels.pullback X π₀) ζ₂ (Cd.e i : K) = 1 → ζ = ζ₂) ∧
      (∀ ζ ∈ Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.components V (_root_.Desingularization.LogRegularModels.pullback X π₀) ρV, ∀ i, Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.ord (_root_.Desingularization.LogRegularModels.pullback X π₀) ζ (Cd.e i : K) = 1 → (i ∈ T ↔ ζ ∈ Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.components V (_root_.Desingularization.LogRegularModels.pullback X π₀) η)) ∧
      ∃ j ∈ T, ∀ ζ ∈ Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.components V (_root_.Desingularization.LogRegularModels.pullback X π₀) ρV, Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.ord (_root_.Desingularization.LogRegularModels.pullback X π₀) ζ (Cd.e j : K) = 0 := by
  classical
  obtain ⟨hXn, hπ₀c, hVn, hlies, -⟩ := id hG
  have hcoh : _root_.Desingularization.LogRegularModels.IsCoherentIdeal V (_root_.Desingularization.LogRegularModels.pullback X π₀) :=
    (F.coherent_ideals.pull_idl hXn
      (Desingularization.WeakFactorization.MonomialTowers.MonomialIdealPairs.isOpenSubspace_self F.normal_variety hVn)
      hlies hπ₀c).1
  obtain ⟨idx, hinj, hidx⟩ := Desingularization.WeakFactorization.BarycentricBlowups.exists_coordinate_index F hG hR Cd hCd
  have hord : ∀ (ζ : Subalgebra k K)
      (hζ : ζ ∈ Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.components V (_root_.Desingularization.LogRegularModels.pullback X π₀) R)
      (c : Fin Cd.r),
      Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.ord (_root_.Desingularization.LogRegularModels.pullback X π₀) ζ (Cd.e c : K) =
        if c = idx ⟨ζ, hζ⟩ then 1 else 0 :=
    fun ζ hζ c => Desingularization.WeakFactorization.MonomialTowers.MonomialIdealPairs.ord_log_coordinate F Cd.e (idx ⟨ζ, hζ⟩)
      (hidx ⟨ζ, hζ⟩).2 (hidx ⟨ζ, hζ⟩).1 c
  have hsub : ∀ {ρ' : Subalgebra k K}, R ≤ ρ' →
      ∀ ζ ∈ Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.components V (_root_.Desingularization.LogRegularModels.pullback X π₀) ρ',
        ζ ∈ Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.components V (_root_.Desingularization.LogRegularModels.pullback X π₀) R := by
    intro ρ' hle ζ hζ
    obtain ⟨h1, h2, h3⟩ := hζ
    exact ⟨h1, hle.trans h2, h3⟩
  obtain ⟨-, H⟩ := Desingularization.WeakFactorization.BarycentricBlowups.star_points F hG hsnc hηV hη h2
  obtain ⟨ρV, hρVV, hRρV, hρρV, -, hρVst, hnsub, ξ', c, hc, hξ'V, hcomp, hcord⟩ := H R hR hRη ρ hρ hd
  have hw := Desingularization.WeakFactorization.BarycentricBlowups.weightedSum_coordinate F hG hηV hR hRη Cd hCd T hTc hT
  have hq : ∀ i, (c : ℚ) * (Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.ord
      (_root_.Desingularization.LogRegularModels.pullback X π₀) ξ' (Cd.e i : K) : ℚ) = if i ∈ T then 1 else 0 :=
    fun i => (hcord _ (Desingularization.WeakFactorization.BarycentricBlowups.coordinate_mem_monomials F hVn hcoh hR Cd hCd i)).trans (hw i)
  have hTne : T.Nonempty := by
    rw [← Finset.card_pos, hTc]
    omega
  obtain ⟨i₀, hi₀⟩ := hTne
  have hc1 : c = 1 := by
    have h := hq i₀
    rw [if_pos hi₀] at h
    have h' : ((c : ℤ) * Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.ord
        (_root_.Desingularization.LogRegularModels.pullback X π₀) ξ' (Cd.e i₀ : K)) = 1 := by
      exact_mod_cast h
    have := Int.eq_one_of_mul_eq_one_right (by positivity) h'
    exact_mod_cast this
  have hξ'ord : ∀ i, Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.ord
      (_root_.Desingularization.LogRegularModels.pullback X π₀) ξ' (Cd.e i : K) = if i ∈ T then 1 else 0 := by
    intro i
    have h := hq i
    rw [hc1, Nat.cast_one, one_mul] at h
    split_ifs at h ⊢ <;> exact_mod_cast h
  have hkey : ∀ (ζ : Subalgebra k K)
      (hζ : ζ ∈ Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.components V (_root_.Desingularization.LogRegularModels.pullback X π₀) R),
      (idx ⟨ζ, hζ⟩ ∈ T ↔ ζ ∈ Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.components V (_root_.Desingularization.LogRegularModels.pullback X π₀) η) := by
    intro ζ hζ
    constructor
    · intro hi
      by_contra hne
      have h1 := hw (idx ⟨ζ, hζ⟩)
      rw [if_pos hi] at h1
      have h0 : Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.weightedOrderSum V
          (_root_.Desingularization.LogRegularModels.pullback X π₀) η (fun _ => 1) (Cd.e (idx ⟨ζ, hζ⟩) : K) = 0 := by
        unfold Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.weightedOrderSum
        apply finsum_eq_zero_of_forall_eq_zero
        intro ξ
        have hξR := hsub hRη ξ.1 ξ.2
        have hne' : idx ⟨ζ, hζ⟩ ≠ idx ⟨ξ.1, hξR⟩ := by
          intro heq
          apply hne
          have := congrArg Subtype.val (hinj heq)
          simp only at this
          rw [this]
          exact ξ.2
        rw [hord ξ.1 hξR (idx ⟨ζ, hζ⟩), if_neg hne']
        simp
      rw [h0] at h1
      norm_num at h1
    · intro hmem
      rw [hT]
      intro hu
      obtain ⟨-, hle, -⟩ := hmem
      apply (hidx ⟨ζ, hζ⟩).2.2.1
      obtain ⟨hu1, hu2, hu3⟩ := hu
      exact ⟨hle hu1, hu2, hle hu3⟩
  have hidx_of : ∀ (ζ : Subalgebra k K)
      (hζ : ζ ∈ Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.components V (_root_.Desingularization.LogRegularModels.pullback X π₀) R)
      (i : Fin Cd.r),
      Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.ord (_root_.Desingularization.LogRegularModels.pullback X π₀) ζ (Cd.e i : K) = 1 →
        i = idx ⟨ζ, hζ⟩ := by
    intro ζ hζ i h
    rw [hord ζ hζ i] at h
    by_contra hne
    rw [if_neg hne] at h
    exact absurd h (by norm_num)
  refine ⟨ρV, hρVV, hRρV, hρρV, hρVst, ξ', hξ'V, hcomp, hξ'ord, ?_, ?_, ?_, ?_⟩
  · intro ζ hζ
    exact ⟨idx ⟨ζ, hsub hRρV ζ hζ⟩, hord ζ (hsub hRρV ζ hζ)⟩
  · intro ζ hζ ζ₂ hζ₂ i h1 h2
    have e1 := hidx_of ζ (hsub hRρV ζ hζ) i h1
    have e2 := hidx_of ζ₂ (hsub hRρV ζ₂ hζ₂) i h2
    have := congrArg Subtype.val (hinj (e1.symm.trans e2))
    simpa using this
  · intro ζ hζ i h1
    have e1 := hidx_of ζ (hsub hRρV ζ hζ) i h1
    subst e1
    exact hkey ζ (hsub hRρV ζ hζ)
  · obtain ⟨ζ₀, hζ₀η, hζ₀ρ⟩ := Set.not_subset.mp hnsub
    have hζ₀R := hsub hRη ζ₀ hζ₀η
    refine ⟨idx ⟨ζ₀, hζ₀R⟩, (hkey ζ₀ hζ₀R).mpr hζ₀η, ?_⟩
    intro ζ hζ
    rw [hord ζ (hsub hRρV ζ hζ), if_neg]
    intro heq
    have := congrArg Subtype.val (hinj heq)
    simp only at this
    apply hζ₀ρ
    rw [this]
    exact hζ

end
end Desingularization.WeakFactorization.StratumCharts
