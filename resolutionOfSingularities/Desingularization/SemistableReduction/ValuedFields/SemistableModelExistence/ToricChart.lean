import Desingularization.SemistableReduction.ValuedFields.SemistableModelExistence.ChartDomain
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.RegularModels.ChartExpansion.ToricChart
open Desingularization.SemistableReduction.RegularModels.LocalUniformization

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}

theorem eval_monotone {K : IntermediateField k Ω} (C' : MonomialChart w K) (U0 : Ω) (hU0 : U0 ≠ 0) (φ : Polynomial Ω)
    (hφ : φ ≠ 0) (hdom : ChartDomain w U0 φ) (hM : ∀ j, φ.coeff j ≠ 0 → C'.monomial (φ.coeff j)) (hU0M : C'.monomial U0)
    (hsmall : ∀ j j0, φ.coeff j ≠ 0 → φ.coeff j0 ≠ 0 →
      w (φ.coeff j * U0 ^ j / (φ.coeff j0 * U0 ^ j0)) < 1 → φ.coeff j * U0 ^ j / (φ.coeff j0 * U0 ^ j0) ∈ C'.R) :
    C'.monomial (φ.eval U0) := by
  classical
  obtain ⟨j0, hj0, hmax⟩ := φ.support.exists_max_image (fun j => w (φ.coeff j) * w U0 ^ j)
    (Polynomial.support_nonempty.2 hφ)
  have hj0' : φ.coeff j0 ≠ 0 := Polynomial.mem_support_iff.1 hj0
  have hD0 : φ.coeff j0 * U0 ^ j0 ≠ 0 := mul_ne_zero hj0' (pow_ne_zero _ hU0)
  have hwD : 0 < w (φ.coeff j0 * U0 ^ j0) := (Valuation.pos_iff w).2 hD0
  have hDM : C'.monomial (φ.coeff j0 * U0 ^ j0) := (hM j0 hj0').mul (hU0M.pow j0)
  have hle : ∀ j ∈ φ.support, w (φ.coeff j * U0 ^ j / (φ.coeff j0 * U0 ^ j0)) ≤ 1 := by
    intro j hj
    rw [map_div₀]
    refine div_le_one_of_le₀ ?_ (by simp)
    simpa only [map_mul, map_pow] using hmax j hj
  have hmem : ∀ j ∈ φ.support, φ.coeff j * U0 ^ j / (φ.coeff j0 * U0 ^ j0) ∈ C'.R := by
    intro j hj
    have hj' := Polynomial.mem_support_iff.1 hj
    rcases lt_or_eq_of_le (hle j hj) with hlt | heq
    · exact hsmall j j0 hj' hj0' hlt
    · exact (((hM j hj').mul (hU0M.pow j)).div hDM).mem_of_eq_one heq
  have hsum : φ.eval U0 =
      φ.coeff j0 * U0 ^ j0 * ∑ j ∈ φ.support, φ.coeff j * U0 ^ j / (φ.coeff j0 * U0 ^ j0) := by
    rw [eval_eq_sum, Polynomial.sum_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_div_assoc', mul_comm (φ.coeff j0 * U0 ^ j0), mul_div_assoc, div_self hD0, mul_one]
  have hQ1 : w (∑ j ∈ φ.support, φ.coeff j * U0 ^ j / (φ.coeff j0 * U0 ^ j0)) = 1 := by
    have hle' := eval_le_of_max w U0 φ j0 (fun j hj => hmax j hj)
    have hge := hdom j0
    have heq : w (φ.eval U0) = w (φ.coeff j0 * U0 ^ j0) := by
      rw [map_mul, map_pow]; exact le_antisymm hle' hge
    rw [hsum, Valuation.map_mul w (φ.coeff j0 * U0 ^ j0)] at heq
    exact mul_left_cancel₀ hwD.ne' (heq.trans (mul_one _).symm)
  rw [hsum]
  exact hDM.mul (C'.isMonomial_unit (sum_mem hmem) hQ1)

theorem exists_toric_chart (hT : ValuationCharts.ToricAdjacentChart k Ω w) (l K : IntermediateField k Ω) (S : MonomialChart w l) (U0 : Ω)
    (hK : l ⊔ k⟮U0⟯ = K) (hU1 : w U0 < 1) (hU0 : U0 ≠ 0) (htr : Transcendental l U0)
    (hRS : HasSameRationalRankAndResidueTranscendenceDegree w l (l ⊔ k⟮U0⟯)) (Φ : Finset (Polynomial Ω)) (hφ : ∀ φ ∈ Φ, φ ≠ 0)
    (hdom : ∀ φ ∈ Φ, ChartDomain w U0 φ) (hmono : ∀ φ ∈ Φ, ∀ j, φ.coeff j ≠ 0 → S.monomial (φ.coeff j)) :
    ∃ C' : MonomialChart w K, S.R ≤ C'.R ∧ (∀ i, C'.monomial (S.x i)) ∧ C'.monomial U0 ∧
      (∀ φ ∈ Φ, C'.monomial (φ.eval U0)) ∧ ∀ A, S.HasDenominatorsOver A → C'.HasDenominatorsOver (A ⊔ Algebra.adjoin (valuationRing k w) {U0}) := by
  classical
  subst hK
  have hdec : ∀ (φ : Polynomial Ω) (j : ℕ), ∃ (γ : k) (e : Ω) (a : Fin S.r → ℤ),
      φ ∈ Φ → φ.coeff j ≠ 0 → γ ≠ 0 ∧ e ∈ S.R ∧ w e = 1 ∧ φ.coeff j = algebraMap k Ω γ * e * Desingularization.SemistableReduction.RegularModels.LocalUniformization.monomial S.x a := by
    intro φ j
    by_cases h : φ ∈ Φ ∧ φ.coeff j ≠ 0
    · obtain ⟨γ, hγ, e, he, he1, a, ha⟩ := hmono φ h.1 j h.2
      exact ⟨γ, e, a, fun _ _ => ⟨hγ, he, he1, ha⟩⟩
    · exact ⟨1, 0, 0, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
  choose γ e a he using hdec
  let u : Option (Fin S.r) → Ω := fun o => Option.elim o U0 S.x
  let b : Polynomial Ω → ℕ → ℕ → Option (Fin S.r) → ℤ := fun φ j j0 o =>
    Option.elim o ((j : ℤ) - j0) (fun i => a φ j i - a φ j0 i)
  let Λ : Finset (k × (Option (Fin S.r) → ℤ)) :=
    (Φ.biUnion fun φ => (φ.support ×ˢ φ.support).image fun jj => (γ φ jj.1 / γ φ jj.2, b φ jj.1 jj.2)).filter
      fun m => m.1 ≠ 0 ∧ w (algebraMap k Ω m.1 * Desingularization.SemistableReduction.RegularModels.LocalUniformization.monomial u m.2) < 1
  obtain ⟨C', ζ, γ', h', n', -, -, hζ1, -, -, -, hR, hmon, hfull, -, -, -, hden⟩ :=
    hT l S U0 hU1 htr hRS Λ (fun m hm => (Finset.mem_filter.1 hm).2)
  have hζR : ζ ∈ C'.R := by
    rw [hR]
    exact ToricChart.le_center w _ ((le_sup_right : Algebra.adjoin (valuationRing k w) _ ≤ S.R ⊔ _)
      (Algebra.subset_adjoin (Set.mem_insert _ _)))
  have hSR : S.R ≤ C'.R := fun f hf => by
    rw [hR]; exact ToricChart.le_center w _ ((le_sup_left : S.R ≤ S.R ⊔ _) hf)
  have hmonoC : ∀ t, C'.monomial (Desingularization.SemistableReduction.RegularModels.LocalUniformization.monomial u t) := by
    intro t
    obtain ⟨γ'', α, β, hγ'', heq⟩ := hmon t
    rw [show Desingularization.SemistableReduction.RegularModels.LocalUniformization.monomial u t = _ from heq]
    exact ((C'.isMonomial_const hγ'').mul (C'.isMonomial_monomial α)).mul ((C'.isMonomial_unit hζR hζ1).zpow β)
  have hU0M : C'.monomial U0 := by
    have := hmonoC (Pi.single none 1)
    rwa [ToricChart.monomial_single] at this
  have hxM : ∀ i, C'.monomial (S.x i) := by
    intro i
    have := hmonoC (Pi.single (some i) 1)
    rwa [ToricChart.monomial_single] at this
  refine ⟨C', hSR, hxM, hU0M, fun φ hφΦ => ?_, hden⟩
  refine eval_monotone C' U0 hU0 φ (hφ φ hφΦ) (hdom φ hφΦ) (fun j hj => (hmono φ hφΦ j hj).of_le hSR hxM) hU0M ?_
  intro j j0 hj hj0 hlt
  obtain ⟨hγj, hej, hej1, hcj⟩ := he φ j hφΦ hj
  obtain ⟨hγ0, he0, he01, hc0⟩ := he φ j0 hφΦ hj0
  have he0ne : e φ j0 ≠ 0 := fun h0 => by
    rw [h0, map_zero] at he01; exact zero_ne_one he01
  have hm0 : Desingularization.SemistableReduction.RegularModels.LocalUniformization.monomial S.x (a φ j0) ≠ 0 := Desingularization.SemistableReduction.RegularModels.LocalUniformization.monomial_ne_zero S.x_ne_zero _
  have hγ0' : algebraMap k Ω (γ φ j0) ≠ 0 := (_root_.map_ne_zero _).2 hγ0
  have hb : Desingularization.SemistableReduction.RegularModels.LocalUniformization.monomial u (b φ j j0) = U0 ^ ((j : ℤ) - j0) * Desingularization.SemistableReduction.RegularModels.LocalUniformization.monomial S.x (a φ j - a φ j0) := by
    rw [ToricChart.monomial_option]; rfl
  have hratio : φ.coeff j * U0 ^ j / (φ.coeff j0 * U0 ^ j0) =
      e φ j / e φ j0 * (algebraMap k Ω (γ φ j / γ φ j0) * Desingularization.SemistableReduction.RegularModels.LocalUniformization.monomial u (b φ j j0)) := by
    rw [hb, ToricChart.monomial_sub _ S.x_ne_zero, zpow_sub₀ hU0, zpow_natCast, zpow_natCast, hcj, hc0, map_div₀]
    field_simp
    try ring
  have hwe : w (e φ j / e φ j0) = 1 := by rw [map_div₀, hej1, he01, div_one]
  rw [hratio] at hlt ⊢
  rw [Valuation.map_mul, hwe, one_mul] at hlt
  have hΛ : (γ φ j / γ φ j0, b φ j j0) ∈ Λ := by
    refine Finset.mem_filter.2 ⟨Finset.mem_biUnion.2 ⟨φ, hφΦ, Finset.mem_image.2 ⟨(j, j0), ?_, rfl⟩⟩,
      div_ne_zero hγj hγ0, hlt⟩
    exact Finset.mem_product.2 ⟨Polynomial.mem_support_iff.2 hj, Polynomial.mem_support_iff.2 hj0⟩
  refine mul_mem (hSR ?_) (hfull _ hΛ).mem
  rw [div_eq_mul_inv]
  exact mul_mem hej (S.inv_mem he0 he01)

end Desingularization.SemistableReduction.RegularModels.ChartExpansion.ToricChart
