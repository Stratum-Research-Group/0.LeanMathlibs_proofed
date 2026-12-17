import Desingularization.LogResolution.ValuationCharts.FFiniteCharts.AdaptedMonomialBasis
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts.GaussExtensions
open Desingularization.LogResolution.ThickLocalUniformization
open Desingularization.LogResolution.LocalMonomialization

variable {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}

theorem exists_eq_eval_div_eval_of_mem_sup_adjoin {K : IntermediateField k Ω} {a f : Ω} (hf : f ∈ (K ⊔ k⟮a⟯ : IntermediateField k Ω)) :
    ∃ P Q : Polynomial Ω, (∀ i, P.coeff i ∈ K) ∧ (∀ i, Q.coeff i ∈ K) ∧ Q.eval a ≠ 0 ∧
      f = P.eval a / Q.eval a := by
  rw [← IntermediateField.restrictScalars_adjoin_eq_sup (K := K) (S := {a})] at hf
  have hf' : f ∈ K⟮a⟯ := hf
  obtain ⟨r, s, e⟩ := (IntermediateField.mem_adjoin_simple_iff K f).1 hf'
  by_cases h0 : (s.map (algebraMap K Ω)).eval a = 0
  · refine ⟨0, 1, fun i => by simp, fun i => ?_, by simp, ?_⟩
    · rw [Polynomial.coeff_one]; split_ifs <;> simp
    · rw [e, Polynomial.aeval_def, Polynomial.aeval_def, ← Polynomial.eval_map, ← Polynomial.eval_map, h0]
      simp
  · refine ⟨r.map (algebraMap K Ω), s.map (algebraMap K Ω), fun i => ?_, fun i => ?_, h0, ?_⟩
    · rw [Polynomial.coeff_map]; exact (r.coeff i).2
    · rw [Polynomial.coeff_map]; exact (s.coeff i).2
    · rw [e, Polynomial.aeval_def, Polynomial.aeval_def, ← Polynomial.eval_map, ← Polynomial.eval_map]

theorem isAdaptedMonomial_mul_of_valuation_eq_one {L : IntermediateField k Ω} {C' : ValuationChart w L} {m e : Ω} (hm : C'.IsAdaptedMonomial m) (he : e ∈ C'.R)
    (he1 : w e = 1) : C'.IsAdaptedMonomial (e * m) := by
  refine ⟨(C'.isMonomial_of_valuation_eq_one he he1).mul hm.1, fun h1 => ?_, fun h1 => ?_⟩
  · rw [map_mul, he1, one_mul] at h1
    exact mul_mem he (hm.2.1 h1)
  · rw [map_mul, he1, one_mul] at h1
    exact ValuationChart.IsMultipleOfFullMonomial.mul_left he (hm.2.2 h1)

theorem mul_pow_eq_mul_laurentMonomial_optionFrame {K : IntermediateField k Ω} (C : ValuationChart w K) (a : Ω) (c e : Ω) (α : Fin C.r → ℤ)
    (hc : c = e * laurentMonomial C.x α) (i : ℕ) :
    c * a ^ i = e * laurentMonomial (optionFrame C a) (fun o => Option.elim o (i : ℤ) α) := by
  rw [hc]
  simp only [laurentMonomial, Fintype.prod_option, optionFrame, Option.elim, zpow_natCast]
  ring

theorem exists_eval_eq_mul_laurentMonomial_of_isGaussVariable {K L : IntermediateField k Ω} (C : ValuationChart w K) (C' : ValuationChart w L) {a : Ω} (hG : IsGaussVariable w K a)
    (hCR : C.R ≤ C'.R) (P : Polynomial Ω) (hP : ∀ i, P.coeff i ∈ K) (hP0 : P.eval a ≠ 0)
    (un : Ω → Ω) (ex : Ω → (Fin C.r → ℤ))
    (hex : ∀ i ∈ P.support, un (P.coeff i) ∈ C.R ∧ w (un (P.coeff i)) = 1 ∧
      P.coeff i = un (P.coeff i) * laurentMonomial C.x (ex (P.coeff i)))
    (hS : ∀ i ∈ P.support, ∀ j ∈ P.support, C'.IsAdaptedMonomial (laurentMonomial (optionFrame C a)
      ((fun o => Option.elim o (i : ℤ) (ex (P.coeff i))) - (fun o => Option.elim o (j : ℤ) (ex (P.coeff j)))))) :
    ∃ i ∈ P.support, ∃ β ∈ C'.R, w β = 1 ∧
      P.eval a = β * un (P.coeff i) * laurentMonomial (optionFrame C a) (fun o => Option.elim o (i : ℤ) (ex (P.coeff i))) := by
  classical
  have ha : a ≠ 0 := hG.1
  have hu0 := optionFrame_ne_zero C ha
  set nn : ℕ → (Option (Fin C.r) → ℤ) := fun i => fun o => Option.elim o (i : ℤ) (ex (P.coeff i)) with hnn
  set T : ℕ → Ω := fun i => P.coeff i * a ^ i with hT
  have hTe : ∀ i ∈ P.support, T i = un (P.coeff i) * laurentMonomial (optionFrame C a) (nn i) := fun i hi =>
    mul_pow_eq_mul_laurentMonomial_optionFrame C a _ _ _ (hex i hi).2.2 i
  have hne : P.support.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty, Ne, Polynomial.support_eq_empty]
    rintro rfl; exact hP0 (by simp)
  obtain ⟨i0, hi0, hmax⟩ := Finset.exists_max_image P.support (fun i => w (T i)) hne
  have hT0 : T i0 ≠ 0 := by
    rw [hTe i0 hi0]
    refine mul_ne_zero (fun h => ?_) (laurentMonomial_ne_zero hu0 _)
    have := (hex i0 hi0).2.1; rw [h, map_zero] at this; exact zero_ne_one this
  have heval : P.eval a = ∑ i ∈ P.support, T i := by
    rw [Polynomial.eval_eq_sum, Polynomial.sum_def]
  set β := ∑ i ∈ P.support, T i / T i0 with hβ
  have hβe : P.eval a = β * T i0 := by
    rw [heval, hβ, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => (div_mul_cancel₀ _ hT0).symm
  have hratio : ∀ i ∈ P.support, T i / T i0 ∈ C'.R := by
    intro i hi
    have hun0 : un (P.coeff i0) ≠ 0 := fun h => by
      have := (hex i0 hi0).2.1; rw [h, map_zero] at this; exact zero_ne_one this
    have e : T i / T i0 = (un (P.coeff i) / un (P.coeff i0)) * laurentMonomial (optionFrame C a) (nn i - nn i0) := by
      rw [hTe i hi, hTe i0 hi0, sub_eq_add_neg, laurentMonomial_add hu0, laurentMonomial_neg]
      field_simp
    have hunit : un (P.coeff i) / un (P.coeff i0) ∈ C'.R := by
      rw [div_eq_mul_inv]
      exact hCR (mul_mem (hex i hi).1 (C.inv_mem (hex i0 hi0).1 (hex i0 hi0).2.1))
    have hunit1 : w (un (P.coeff i) / un (P.coeff i0)) = 1 := by
      rw [map_div₀, (hex i hi).2.1, (hex i0 hi0).2.1, div_one]
    rw [e]
    refine mul_mem hunit ((hS i hi i0 hi0).2.1 ?_)
    have h1 : w (T i / T i0) ≤ 1 := by
      rw [map_div₀]
      exact div_le_one_of_le₀ (hmax i hi) zero_le
    rw [e, map_mul, hunit1, one_mul] at h1
    exact h1
  have hβR : β ∈ C'.R := sum_mem fun i hi => hratio i hi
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
  refine ⟨i0, hi0, β, hβR, hβ1, ?_⟩
  rw [hβe, hTe i0 hi0, mul_assoc]

theorem existsProductChartCofinal_of_existsProductChart (hP : ExistsProductChart k Ω w) : ExistsProductChartCofinal k Ω w := by
  classical
  intro κ K a hG hExtLevelUnique C₀ hC₀G A' hA' Ψ hΨ
  have ha : a ≠ 0 := hG.1
  set K' := (K ⊔ k⟮a⟯ : IntermediateField k Ω) with hK'
  obtain ⟨B, hB, hC₀B'⟩ := hC₀G
  have hC₀B : C₀.R = centerSubalgebra w B := SetLike.coe_injective (hC₀B'.trans (coe_centerSubalgebra (w := w) B).symm)
  obtain ⟨gB, hgB⟩ := hB.exists_finset_eq_adjoin_union
  obtain ⟨gA, hgA⟩ := hA'.exists_finset_eq_adjoin_union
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
    · exact (le_sup_left : K ≤ K') (hB.le_toSubalgebra (hgB ▸ Algebra.subset_adjoin (Or.inr hγ)))
  set F : Finset Ω := Ψ ∪ gA.filter (· ≠ 0) ∪ (Gs.image qq).filter (· ≠ 0) with hFdef
  have hF : ∀ f ∈ F, f ∈ K' ∧ f ≠ 0 := by
    intro f hf
    rcases Finset.mem_union.1 hf with hf | hf
    · rcases Finset.mem_union.1 hf with hf | hf
      · exact hΨ f hf
      · obtain ⟨hf, h0⟩ := Finset.mem_filter.1 hf
        exact ⟨hA'K' f (hgA ▸ Algebra.subset_adjoin (Or.inr hf)), h0⟩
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
      exact ⟨C₀.mem_of_mem_centerRing (C₀.x_mem i).1, C₀.monomialCoords_ne_zero i⟩
    · obtain ⟨P, hP', hψ⟩ := Finset.mem_biUnion.1 hψ
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hψ
      exact ⟨(hpolys P hP').1 i, Polynomial.mem_support_iff.1 hi⟩
  obtain ⟨C, hCG, hCB, hCS⟩ := hExtLevelUnique B hB ΨK hΨK
  have hLE : C₀.IsDominatedBy C := by
    refine ⟨hCB.mono (by rw [hC₀B]; exact le_centerSubalgebra B) ?_, fun i => (hCS _ ?_).1⟩
    · rw [hC₀B, ← C.centerSubalgebra_centerRing]; exact centerSubalgebra_mono hCB.1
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
  obtain ⟨C', hprod, hC'G, hsees⟩ := hP K C a hG S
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
    exists_eval_eq_mul_laurentMonomial_of_isGaussVariable C C' hG hprod.1 P (hpolys P hP').1 (hpolys P hP').2 un ex (hcoefM P hP')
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
    have hne : ∀ z : Ω, w z = 1 → z ≠ 0 := fun z hz h => by rw [h, map_zero] at hz; exact zero_ne_one hz
    have e : f = (β * un ((PP f).coeff i) * (β' * un ((QQ f).coeff j))⁻¹) *
        laurentMonomial (optionFrame C a) (nn (PP f) i - nn (QQ f) j) := by
      conv_lhs => rw [hfe, hPe, hQe]
      rw [sub_eq_add_neg, laurentMonomial_add hu0, laurentMonomial_neg]
      have h1 := hne _ hβ1'
      have h2 := hne _ hu1'
      have h3 := laurentMonomial_ne_zero hu0 (nn (QQ f) j)
      field_simp
    rw [e]
    refine isAdaptedMonomial_mul_of_valuation_eq_one (hdiff _ hPm _ hQm i hi j hj) ?_ ?_
    · refine mul_mem (mul_mem hβ (hprod.1 hu)) (C'.inv_mem (mul_mem hβ' (hprod.1 hu')) ?_)
      rw [map_mul, hβ1', hu1', one_mul]
    · rw [map_mul, map_inv₀, map_mul, map_mul, hβ1, hu1, hβ1', hu1']; simp
  have hA'R : A' ≤ C'.R := by
    refine hgA.le.trans (Algebra.adjoin_le ?_)
    rintro g (hg | hg)
    · exact hprod.1 (hCB.1 (hB.ground_subset g hg))
    by_cases h0 : g = 0
    · rw [h0]; exact zero_mem _
    · have hgF : g ∈ F := Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hg, h0⟩))
      exact (hseesF g hgF).2.1 (hA'.2.1 g (hgA ▸ Algebra.subset_adjoin (Or.inr hg)))
  refine ⟨C, C', hCG, hC'G κ hCG, hLE, hprod, ⟨hA'R, fun f hf => ?_⟩, fun ψ hψ =>
    hseesF ψ (Finset.mem_union_left _ (Finset.mem_union_left _ hψ))⟩
  have h1 := hprod.2.2.2.1 B hCB f hf
  obtain ⟨D, hAD, hD⟩ := C'.exists_subalgebra_hasMonomialDenIn A'
  have hGD : ∀ γ ∈ Gs, γ ∈ D := by
    intro γ hγ
    obtain ⟨hq, hγq, hq0⟩ := hqq γ (hGsK' γ hγ)
    by_cases h0 : qq γ = 0
    · rw [hq0 h0]; exact zero_mem _
    · have hqF : qq γ ∈ F := Finset.mem_union_right _ (Finset.mem_filter.2 ⟨Finset.mem_image.2 ⟨γ, hγ, rfl⟩, h0⟩)
      exact (hD γ).2 ⟨qq γ, hq, (hseesF _ hqF).1, hγq⟩
  have hle : B ⊔ Algebra.adjoin k {a} ≤ D := by
    refine sup_le ?_ (Algebra.adjoin_le ?_)
    · refine hgB.le.trans (Algebra.adjoin_le ?_)
      rintro γ (hγ | hγ)
      · exact hAD (hA'.ground_subset γ hγ)
      · exact hGD γ (Finset.mem_insert_of_mem hγ)
    · intro x hx
      rw [Set.mem_singleton_iff] at hx
      rw [hx]; exact hGD a (Finset.mem_insert_self _ _)
  exact ValuationChart.HasMonomialDenIn.trans (fun g hg => (hD g).1 (hle hg)) h1

end Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts.GaussExtensions
