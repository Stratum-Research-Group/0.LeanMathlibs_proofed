import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Charts.GaussExtensionUnitMonomial
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Charts.HenselizationDescentProperties
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Charts.ProductChartRefinement
open IntermediateField Polynomial
open scoped NNReal

universe u

namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.GaussEvaluations
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization

variable {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}

theorem exists_eval_eq_unit_mul_term_of_ratio_mem {K L : IntermediateField k Ω} (C' : ValuationChart w L) {a : Ω} (hG : IsGaussVariable w K a)
    (P : Polynomial Ω) (hP : ∀ i, P.coeff i ∈ K) (hP0 : P.eval a ≠ 0)
    (hS : ∀ i ∈ P.support, ∀ j ∈ P.support, w (P.coeff i * a ^ i / (P.coeff j * a ^ j)) ≤ 1 →
      P.coeff i * a ^ i / (P.coeff j * a ^ j) ∈ C'.R) :
    ∃ i ∈ P.support, ∃ β ∈ C'.R, w β = 1 ∧ P.eval a = β * (P.coeff i * a ^ i) := by
  classical
  have ha : a ≠ 0 := hG.1
  set T : ℕ → Ω := fun i => P.coeff i * a ^ i with hT
  have hne : P.support.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty, Ne, Polynomial.support_eq_empty]
    rintro rfl; exact hP0 (by simp)
  obtain ⟨i0, hi0, hmax⟩ := Finset.exists_max_image P.support (fun i => w (T i)) hne
  have hT0 : T i0 ≠ 0 := mul_ne_zero (Polynomial.mem_support_iff.1 hi0) (pow_ne_zero _ ha)
  have heval : P.eval a = ∑ i ∈ P.support, T i := by
    rw [Polynomial.eval_eq_sum, Polynomial.sum_def]
  set β := ∑ i ∈ P.support, T i / T i0 with hβ
  have hβe : P.eval a = β * T i0 := by
    rw [heval, hβ, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => (div_mul_cancel₀ _ hT0).symm
  have hβR : β ∈ C'.R := sum_mem fun i hi => hS i hi i0 hi0 (by
    rw [map_div₀]; exact div_le_one_of_le₀ (hmax i hi) zero_le)
  have hβ1 : w β = 1 := by
    have hwT0 : w (T i0) ≠ 0 := (Valuation.ne_zero_iff w).2 hT0
    have hle : w (P.eval a) ≤ w (T i0) := by
      rw [heval]
      exact Valuation.map_sum_le w fun i hi => hmax i hi
    have hge : w (T i0) ≤ w (P.eval a) := by
      have := hG.2 P hP i0
      rwa [← map_pow, ← map_mul] at this
    have : w (P.eval a) = w β * w (T i0) := by rw [hβe, map_mul]
    have heq : w β * w (T i0) = 1 * w (T i0) := by rw [← this, one_mul]; exact le_antisymm hle hge
    exact mul_right_cancel₀ hwT0 heq
  exact ⟨i0, hi0, β, hβR, hβ1, hβe⟩

end Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.GaussEvaluations

namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.ProductCharts Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.GaussEvaluations

variable {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}

theorem productChartsCofinal_of_existsToricRefinement [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k] [IsAlgClosed Ω]
    (hP : ExistsProductChart k Ω w) (hTor : ExistsToricRefinement k Ω w) : ProductChartsCofinal k Ω w := by
  classical
  intro K a hG hLocalUniformization C₀ A' hA' Ψ hΨ
  have ha : a ≠ 0 := hG.1
  set K' := (K ⊔ k⟮a⟯ : IntermediateField k Ω) with hK'
  obtain ⟨B, hB, hC₀B⟩ := C₀.exists_isAffineModel_eq_centerSubalgebra
  obtain ⟨gB, hgB⟩ := hB.1
  obtain ⟨gA, hgA⟩ := hA'.1
  have haK' : a ∈ K' := (le_sup_right : k⟮a⟯ ≤ K') (mem_adjoin_simple_self k a)
  have hA'K' : ∀ g ∈ A', g ∈ K' := fun g hg => hA'.le_restrictScalars hg
  have hden : ∀ γ : Ω, ∃ q : Ω, γ ∈ K' → q ∈ A' ∧ γ * q ∈ A' ∧ (q = 0 → γ = 0) := by
    intro γ
    by_cases hγ : γ ∈ K'
    · obtain ⟨p, hp, q, hq, e⟩ := (hA'.2.2 γ).1 hγ
      refine ⟨q, fun _ => ⟨hq, ?_, fun h0 => by rw [e, h0, div_zero]⟩⟩
      by_cases h0 : q = 0
      · rw [h0, mul_zero]; exact zero_mem _
      · rw [e, div_mul_cancel₀ _ h0]; exact hp
    · exact ⟨0, fun h => absurd h hγ⟩
  choose qq hqq using hden
  set Gs : Finset Ω := insert a gB with hGs
  have hGsK' : ∀ γ ∈ Gs, γ ∈ K' := by
    intro γ hγ
    rcases Finset.mem_insert.1 hγ with rfl | hγ
    · exact haK'
    · exact (le_sup_left : K ≤ K') (hB.le_restrictScalars (hgB ▸ Algebra.subset_adjoin hγ))
  set F : Finset Ω := Ψ ∪ gA.filter (· ≠ 0) ∪ (Gs.image qq).filter (· ≠ 0) with hFdef
  have hF : ∀ f ∈ F, f ∈ K' ∧ f ≠ 0 := by
    intro f hf
    rcases Finset.mem_union.1 hf with hf | hf
    · rcases Finset.mem_union.1 hf with hf | hf
      · exact hΨ f hf
      · obtain ⟨hf, h0⟩ := Finset.mem_filter.1 hf
        exact ⟨hA'K' f (hgA ▸ Algebra.subset_adjoin hf), h0⟩
    · obtain ⟨hf, h0⟩ := Finset.mem_filter.1 hf
      obtain ⟨γ, hγ, rfl⟩ := Finset.mem_image.1 hf
      exact ⟨hA'K' _ (hqq γ (hGsK' γ hγ)).1, h0⟩
  have hrep : ∀ f : Ω, ∃ P Q : Polynomial Ω, f ∈ K' → ((∀ i, P.coeff i ∈ K) ∧ (∀ i, Q.coeff i ∈ K) ∧
      Q.eval a ≠ 0 ∧ f = P.eval a / Q.eval a) := by
    intro f
    by_cases hf : f ∈ K'
    · obtain ⟨P, Q, h⟩ := exists_eq_eval_div_eval_of_mem_sup_adjoin hf
      exact ⟨P, Q, fun _ => h⟩
    · exact ⟨0, 0, fun h => absurd h hf⟩
  choose PP QQ hPQ using hrep
  set polys : Finset (Polynomial Ω) := F.image PP ∪ F.image QQ with hpolysdef
  have hpolys : ∀ P ∈ polys, (∀ i, P.coeff i ∈ K) ∧ P.eval a ≠ 0 := by
    intro P hP'
    rcases Finset.mem_union.1 hP' with hP' | hP'
    · obtain ⟨f, hf, rfl⟩ := Finset.mem_image.1 hP'
      obtain ⟨h1, -, hQ0, hfe⟩ := hPQ f (hF f hf).1
      refine ⟨h1, fun h0 => (hF f hf).2 ?_⟩
      rw [hfe, h0, zero_div]
    · obtain ⟨f, hf, rfl⟩ := Finset.mem_image.1 hP'
      obtain ⟨-, h2, hQ0, -⟩ := hPQ f (hF f hf).1
      exact ⟨h2, hQ0⟩
  set ΨK : Finset Ω := Finset.univ.image C₀.x ∪ polys.biUnion (fun P => P.support.image P.coeff) with hΨKdef
  have hΨK : ∀ ψ ∈ ΨK, ψ ∈ K ∧ ψ ≠ 0 := by
    intro ψ hψ
    rcases Finset.mem_union.1 hψ with hψ | hψ
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hψ
      exact ⟨C₀.mem_field_of_mem_ring (C₀.x_mem i).1, C₀.boundaryCoord_ne_zero i⟩
    · obtain ⟨P, hP', hψ⟩ := Finset.mem_biUnion.1 hψ
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hψ
      exact ⟨(hpolys P hP').1 i, Polynomial.mem_support_iff.1 hi⟩
  obtain ⟨C, hCB, hCS⟩ := hLocalUniformization B hB ΨK hΨK
  have hLE' : C₀.IsRefinedBy C := by
    refine ⟨hCB.mono (by rw [hC₀B]; exact le_centerSubalgebra B) ?_, fun i => (hCS _ ?_).1⟩
    · rw [hC₀B, ← C.centerSubalgebra_ring]; exact centerSubalgebra_mono hCB.1
    · exact Finset.mem_union_left _ (Finset.mem_image.2 ⟨i, Finset.mem_univ _, rfl⟩)
  obtain ⟨C', hprod, -⟩ := hP K C a hG ∅
  set Tm : Finset Ω := polys.biUnion (fun P => P.support.image (fun i => P.coeff i * a ^ i)) with hTmdef
  have hTmem : ∀ P ∈ polys, ∀ i ∈ P.support, P.coeff i * a ^ i ∈ Tm := fun P hP' i hi =>
    Finset.mem_biUnion.2 ⟨P, hP', Finset.mem_image.2 ⟨i, hi, rfl⟩⟩
  have hTm : ∀ ψ ∈ Tm, C'.IsMonomial ψ := by
    intro ψ hψ
    obtain ⟨P, hP', hψ⟩ := Finset.mem_biUnion.1 hψ
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hψ
    have hc : C.IsMonomial (P.coeff i) :=
      (hCS _ (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨P, hP', Finset.mem_image.2 ⟨i, hi, rfl⟩⟩))).1
    exact (hc.of_ring_le hprod.1 hprod.2.2.1).mul (hprod.2.1.pow i)
  obtain ⟨C'', hLE, -, hrat, ⟨e, γ, γ₀, hγ, -⟩, -, -, hxy, hW, -⟩ := hTor _ C' Tm hTm (1 / 2) (by norm_num)
  have hprod' : IsProductChart C a C'' := isProductChart_of_isRefinedBy_boundaryCoord hprod hLE e γ hγ hxy hW
  have hdom : ∀ P ∈ polys, ∃ i ∈ P.support, ∃ β ∈ C''.R, w β = 1 ∧ P.eval a = β * (P.coeff i * a ^ i) :=
    fun P hP' => exists_eval_eq_unit_mul_term_of_ratio_mem C'' hG P (hpolys P hP').1 (hpolys P hP').2
      (fun i hi j hj h1 => (hrat _ (hTmem P hP' i hi) _ (hTmem P hP' j hj)).2.1 h1)
  have hseesF : ∀ f ∈ F, C''.IsAdaptedMonomial f := by
    intro f hf
    obtain ⟨-, -, hQ0, hfe⟩ := hPQ f (hF f hf).1
    have hPm : PP f ∈ polys := Finset.mem_union_left _ (Finset.mem_image.2 ⟨f, hf, rfl⟩)
    have hQm : QQ f ∈ polys := Finset.mem_union_right _ (Finset.mem_image.2 ⟨f, hf, rfl⟩)
    obtain ⟨i, hi, β, hβ, hβ1, hPe⟩ := hdom _ hPm
    obtain ⟨j, hj, β', hβ', hβ1', hQe⟩ := hdom _ hQm
    have hne : ∀ z : Ω, w z = 1 → z ≠ 0 := fun z hz h => by rw [h, map_zero] at hz; exact zero_ne_one hz
    have hT' : (QQ f).coeff j * a ^ j ≠ 0 := mul_ne_zero (Polynomial.mem_support_iff.1 hj) (pow_ne_zero _ ha)
    have e : f = (β * β'⁻¹) * ((PP f).coeff i * a ^ i / ((QQ f).coeff j * a ^ j)) := by
      have h1 := hne _ hβ1'
      refine hfe.trans ?_
      rw [hPe, hQe]
      field_simp
    rw [e]
    refine isAdaptedMonomial_unit_mul (hrat _ (hTmem _ hPm i hi) _ (hTmem _ hQm j hj)) ?_ ?_
    · exact mul_mem hβ (C''.inv_mem_of_valuation_eq_one hβ' hβ1')
    · rw [map_mul, map_inv₀, hβ1, hβ1']; simp
  have hA'R : A' ≤ C''.R := by
    rw [← hgA]
    refine Algebra.adjoin_le fun g hg => ?_
    by_cases h0 : g = 0
    · rw [h0]; exact zero_mem _
    · have hgF : g ∈ F := Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hg, h0⟩))
      exact (hseesF g hgF).2.1 (hA'.2.1 g (hgA ▸ Algebra.subset_adjoin hg))
  refine ⟨C, C'', hLE', hprod', ⟨hA'R, fun f hf => ?_⟩, fun ψ hψ =>
    hseesF ψ (Finset.mem_union_left _ (Finset.mem_union_left _ hψ))⟩
  have h1 := hprod'.2.2.2.1 B hCB f hf
  obtain ⟨D, hAD, hD⟩ := C''.exists_subalgebra_mem_iff_hasMonomialDenominator A'
  have hGD : ∀ γ ∈ Gs, γ ∈ D := by
    intro γ hγ
    obtain ⟨hq, hγq, hq0⟩ := hqq γ (hGsK' γ hγ)
    by_cases h0 : qq γ = 0
    · rw [hq0 h0]; exact zero_mem _
    · have hqF : qq γ ∈ F := Finset.mem_union_right _ (Finset.mem_filter.2 ⟨Finset.mem_image.2 ⟨γ, hγ, rfl⟩, h0⟩)
      exact (hD γ).2 ⟨qq γ, hq, (hseesF _ hqF).1, hγq⟩
  have hle : B ⊔ Algebra.adjoin (groundValuationRing k w) {a} ≤ D := by
    refine sup_le ?_ (Algebra.adjoin_le ?_)
    · rw [← hgB]
      exact Algebra.adjoin_le fun γ hγ => hGD γ (Finset.mem_insert_of_mem hγ)
    · intro x hx
      rw [Set.mem_singleton_iff] at hx
      rw [hx]; exact hGD a (Finset.mem_insert_self _ _)
  exact ValuationChart.HasMonomialDenominator.trans (fun g hg => (hD g).1 (hle hg)) h1

end Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts
