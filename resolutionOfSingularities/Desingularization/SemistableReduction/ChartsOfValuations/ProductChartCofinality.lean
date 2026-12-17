import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.ChartsOfValuations.ProductChartCofinalityEval
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.Charts
open Desingularization.SemistableReduction.LocalMonomialization Desingularization.SemistableReduction.Charts.ProductChart Desingularization.SemistableReduction.Charts.GaussChartCofinality

variable {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}

theorem productChartsCofinal_of_existsProductChart [Desingularization.PerfectBaseField k] [IsAlgClosed Ω] (hw : ∀ c : k, c ≠ 0 → w (algebraMap k Ω c) = 1)
    (hP : ExistsProductChartSeeingMonomials k Ω w) : ProductChartsCofinal k Ω w := by
  classical
  intro K a hG hLocalUniformization C₀ A' hA' Ψ hΨ
  have ha : a ≠ 0 := hG.1
  set K' := (K ⊔ k⟮a⟯ : IntermediateField k Ω) with hK'
  obtain ⟨B, hB, hC₀B⟩ := C₀.exists_isAffineModel_localRing_eq
  obtain ⟨gB, hgB⟩ := hB.1
  obtain ⟨gA, hgA⟩ := hA'.1
  have haK' : a ∈ K' := (le_sup_right : k⟮a⟯ ≤ K') (mem_adjoin_simple_self k a)
  have hA'K' : ∀ g ∈ A', g ∈ K' := fun g hg => hA'.le_toSubalgebra hg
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
    · exact (le_sup_left : K ≤ K') (hB.le_toSubalgebra (hgB ▸ Algebra.subset_adjoin hγ))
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
    · obtain ⟨P, Q, h⟩ := exists_eq_eval_div_eval hf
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
      exact ⟨C₀.mem_field_of_mem_localRing (C₀.x_mem i).1, C₀.monomialCoordinates_ne_zero i⟩
    · obtain ⟨P, hP', hψ⟩ := Finset.mem_biUnion.1 hψ
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hψ
      exact ⟨(hpolys P hP').1 i, Polynomial.mem_support_iff.1 hi⟩
  obtain ⟨C, hCB, hCS⟩ := hLocalUniformization B hB ΨK hΨK
  have hLE : C₀.IsDominatedBy C := by
    refine ⟨hCB.mono (by rw [hC₀B]; exact le_localizationAtCenterSubalgebra B) ?_, fun i => (hCS _ ?_).1⟩
    · rw [hC₀B, ← C.localizationAtCenterSubalgebra_localRing]; exact localizationAtCenterSubalgebra_mono hCB.1
    · exact Finset.mem_union_left _ (Finset.mem_image.2 ⟨i, Finset.mem_univ _, rfl⟩)
  have hch : ∀ h : Ω, ∃ e : Ω, ∃ α : Fin C.r → ℤ, C.IsMonomial h → (e ∈ C.R ∧ w e = 1 ∧ h = e * laurentMonomial C.x α) := by
    intro h
    by_cases hm : C.IsMonomial h
    · obtain ⟨e, he, he1, α, rfl⟩ := hm
      exact ⟨e, α, fun _ => ⟨he, he1, rfl⟩⟩
    · exact ⟨0, 0, fun h' => absurd h' hm⟩
  choose un ex hunex using hch
  set nn : Polynomial Ω → ℕ → (Option (Fin C.r) → ℤ) :=
    fun P i => fun o => Option.elim o (i : ℤ) (ex (P.coeff i)) with hnn
  set terms : Finset (Option (Fin C.r) → ℤ) := polys.biUnion (fun P => P.support.image (nn P)) with htermsdef
  set S : Finset (Option (Fin C.r) → ℤ) := (terms ×ˢ terms).image (fun p => p.1 - p.2) with hSdef
  obtain ⟨C', hprod, hsees⟩ := hP K C a hG S
  have hu0 := optionFrame_ne_zero C ha
  have hdiff : ∀ P ∈ polys, ∀ Q ∈ polys, ∀ i ∈ P.support, ∀ j ∈ Q.support,
      C'.IsAdaptedMonomial (laurentMonomial (optionFrame C a) (nn P i - nn Q j)) := by
    intro P hP' Q hQ' i hi j hj
    refine hsees _ (Finset.mem_image.2 ⟨(nn P i, nn Q j), Finset.mem_product.2 ⟨?_, ?_⟩, rfl⟩)
    · exact Finset.mem_biUnion.2 ⟨P, hP', Finset.mem_image.2 ⟨i, hi, rfl⟩⟩
    · exact Finset.mem_biUnion.2 ⟨Q, hQ', Finset.mem_image.2 ⟨j, hj, rfl⟩⟩
  have hcoefM : ∀ P ∈ polys, ∀ i ∈ P.support, un (P.coeff i) ∈ C.R ∧ w (un (P.coeff i)) = 1 ∧
      P.coeff i = un (P.coeff i) * laurentMonomial C.x (ex (P.coeff i)) := by
    intro P hP' i hi
    refine hunex _ (hCS _ (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨P, hP', ?_⟩))).1
    exact Finset.mem_image.2 ⟨i, hi, rfl⟩
  have hdom : ∀ P ∈ polys, ∃ i ∈ P.support, ∃ β ∈ C'.R, w β = 1 ∧
      P.eval a = β * un (P.coeff i) * laurentMonomial (optionFrame C a) (nn P i) := fun P hP' =>
    exists_eval_eq_unit_mul_laurentMonomial C C' hG hprod.1 P (hpolys P hP').1 (hpolys P hP').2 un ex (hcoefM P hP')
      (fun i hi j hj => hdiff P hP' P hP' i hi j hj)
  have hseesF : ∀ f ∈ F, C'.IsAdaptedMonomial f := by
    intro f hf
    obtain ⟨-, -, hQ0, hfe⟩ := hPQ f (hF f hf).1
    have hPm : PP f ∈ polys := Finset.mem_union_left _ (Finset.mem_image.2 ⟨f, hf, rfl⟩)
    have hQm : QQ f ∈ polys := Finset.mem_union_right _ (Finset.mem_image.2 ⟨f, hf, rfl⟩)
    obtain ⟨i, hi, β, hβ, hβ1, hPe⟩ := hdom _ hPm
    obtain ⟨j, hj, β', hβ', hβ1', hQe⟩ := hdom _ hQm
    obtain ⟨hu, hu1, -⟩ := hcoefM _ hPm i hi
    obtain ⟨hu', hu1', -⟩ := hcoefM _ hQm j hj
    have hne : ∀ z : Ω, w z = 1 → z ≠ 0 := fun z hz h => by
      rw [h, map_zero] at hz; exact zero_ne_one hz
    have e : f = (β * un ((PP f).coeff i) * (β' * un ((QQ f).coeff j))⁻¹) *
        laurentMonomial (optionFrame C a) (nn (PP f) i - nn (QQ f) j) := by
      conv_lhs => rw [hfe, hPe, hQe]
      rw [sub_eq_add_neg, laurentMonomial_add hu0, laurentMonomial_neg]
      have h1 := hne _ hβ1'
      have h2 := hne _ hu1'
      have h3 := laurentMonomial_ne_zero hu0 (nn (QQ f) j)
      field_simp
    rw [e]
    refine isAdaptedMonomial_unit_mul (hdiff _ hPm _ hQm i hi j hj) ?_ ?_
    · refine mul_mem (mul_mem hβ (hprod.1 hu)) (C'.inv_mem (mul_mem hβ' (hprod.1 hu')) ?_)
      rw [map_mul, hβ1', hu1', one_mul]
    · rw [map_mul, map_inv₀, map_mul, map_mul, hβ1, hu1, hβ1', hu1']; simp
  have hA'R : A' ≤ C'.R := by
    rw [← hgA]
    refine Algebra.adjoin_le fun g hg => ?_
    by_cases h0 : g = 0
    · rw [h0]; exact zero_mem _
    · have hgF : g ∈ F :=
        Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hg, h0⟩))
      exact (hseesF g hgF).2.1 (hA'.2.1 g (hgA ▸ Algebra.subset_adjoin hg))
  refine ⟨C, C', hLE, hprod, ⟨hA'R, fun f hf => ?_⟩, fun ψ hψ =>
    hseesF ψ (Finset.mem_union_left _ (Finset.mem_union_left _ hψ))⟩
  have h1 := hprod.2.2.2.1 B hCB f hf
  obtain ⟨D, hAD, hD⟩ := C'.exists_subalgebra_hasMonomialDenominator_iff A'
  have hGD : ∀ γ ∈ Gs, γ ∈ D := by
    intro γ hγ
    obtain ⟨hq, hγq, hq0⟩ := hqq γ (hGsK' γ hγ)
    by_cases h0 : qq γ = 0
    · rw [hq0 h0]; exact zero_mem _
    · have hqF : qq γ ∈ F :=
        Finset.mem_union_right _ (Finset.mem_filter.2 ⟨Finset.mem_image.2 ⟨γ, hγ, rfl⟩, h0⟩)
      exact (hD γ).2 ⟨qq γ, hq, (hseesF _ hqF).1, hγq⟩
  have hle : B ⊔ Algebra.adjoin k {a} ≤ D := by
    refine sup_le ?_ (Algebra.adjoin_le ?_)
    · rw [← hgB]
      exact Algebra.adjoin_le fun γ hγ => hGD γ (Finset.mem_insert_of_mem hγ)
    · intro x hx
      rw [Set.mem_singleton_iff] at hx
      rw [hx]; exact hGD a (Finset.mem_insert_self _ _)
  exact MonomialChart.HasMonomialDenominator.trans (fun g hg => (hD g).1 (hle hg)) h1

end Desingularization.SemistableReduction.Charts
