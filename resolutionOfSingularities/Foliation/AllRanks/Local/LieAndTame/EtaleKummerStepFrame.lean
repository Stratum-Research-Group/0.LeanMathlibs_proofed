import Foliation.AllRanks.Local.LieAndTame.BoundedTraceFrameOfGenerator

open Polynomial
open scoped IntermediateField

universe u

namespace Foliation.AllRanks.Local.LieAndTame

variable {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [IsAlgClosed Ω]

theorem hasBoundedTraceFrame_adjoin_etale_root {F : Type*} [Field F] [Algebra F Ω] [CharZero F] {α : Ω} {q : F[X]} (hq : q.Monic)
    (hqc : ∀ i, ‖algebraMap F Ω (q.coeff i)‖ ≤ 1) (hq0 : aeval α q = 0)
    (hq1 : ‖aeval α (derivative q)‖ = 1) :
    IsIntegral F α ∧ HasBoundedTraceFrame F F⟮α⟯ (algebraMap F⟮α⟯ Ω) := by
  have hα : IsIntegral F α := ⟨q, hq, by rwa [← aeval_def]⟩
  refine ⟨hα, ?_⟩
  set g := q.map (algebraMap F Ω) with hg
  have hgm : g.Monic := hq.map _
  have hgc : ∀ i, ‖g.coeff i‖ ≤ 1 := fun i => by rw [hg, coeff_map]; exact hqc i
  obtain ⟨h, hh⟩ := minpoly.dvd F α hq0
  have hroots : ∀ β : Ω, aeval β (minpoly F α) = 0 → ‖β‖ ≤ 1 := by
    intro β hβ
    apply Curves.Local.Derivations.norm_root_le_one_of_monic_of_norm_coeff_le_one hgm hgc
    rw [IsRoot, hg, eval_map_algebraMap, hh, _root_.map_mul, hβ, zero_mul]
  have hαn : ‖α‖ ≤ 1 := hroots α (minpoly.aeval F α)
  have hhm : h.Monic := Monic.of_mul_monic_left (minpoly.monic hα) (hh ▸ hq)
  set H := h.map (algebraMap F Ω) with hH
  have hHm : H.Monic := hhm.map _
  have hHroots : ∀ β ∈ H.roots, ‖β‖ ≤ 1 := by
    intro β hβ
    rw [mem_roots hHm.ne_zero, IsRoot, hH, eval_map_algebraMap] at hβ
    apply Curves.Local.Derivations.norm_root_le_one_of_monic_of_norm_coeff_le_one hgm hgc
    rw [IsRoot, hg, eval_map_algebraMap, hh, _root_.map_mul, hβ, mul_zero]
  have hHc : ∀ i, ‖H.coeff i‖ ≤ 1 := by
    intro i
    have := norm_coeff_mul_pow_le_of_norm_roots_le zero_le_one hHm hHroots i
    simpa using this
  have hHa : ‖aeval α h‖ ≤ 1 := by
    rw [aeval_def, eval₂_eq_eval_map, ← hH]; exact norm_eval_le_one_of_norm_coeff_le_one hHc hαn
  have hD : aeval α (derivative q) = aeval α (derivative (minpoly F α)) * aeval α h := by
    rw [hh, derivative_mul, _root_.map_add, _root_.map_mul, _root_.map_mul, minpoly.aeval, zero_mul, add_zero]
  apply hasBoundedTraceFrame_adjoin_of_norm_aeval_derivative_minpoly hα one_pos hroots
  rw [one_pow]
  have : (1 : ℝ) ≤ ‖aeval α (derivative (minpoly F α))‖ * ‖aeval α h‖ := by
    rw [← norm_mul, ← hD, hq1]
  calc (1 : ℝ) ≤ ‖aeval α (derivative (minpoly F α))‖ * ‖aeval α h‖ := this
    _ ≤ ‖aeval α (derivative (minpoly F α))‖ * 1 := mul_le_mul_of_nonneg_left hHa (norm_nonneg _)
    _ = _ := mul_one _

theorem hasBoundedTraceFrame_adjoin_prime_root {F : Type*} [Field F] [Algebra F Ω] [CharZero F]
    (hres : ∀ n : ℕ, n ≠ 0 → ‖(n : Ω)‖ = 1) {α : Ω} {p : ℕ} (hp : p.Prime) {c : F}
    (hα : α ^ p = algebraMap F Ω c) (hc : ∀ b : F, b ^ p ≠ c) :
    IsIntegral F α ∧ HasBoundedTraceFrame F F⟮α⟯ (algebraMap F⟮α⟯ Ω) := by
  have hirr := X_pow_sub_C_irreducible_of_prime hp hc
  have hmon : (X ^ p - C c : F[X]).Monic := monic_X_pow_sub_C c hp.ne_zero
  have hroot : aeval α (X ^ p - C c : F[X]) = 0 := by
    rw [_root_.map_sub, _root_.map_pow, aeval_X, aeval_C, hα, sub_self]
  have hint : IsIntegral F α := ⟨_, hmon, by rwa [← aeval_def]⟩
  refine ⟨hint, ?_⟩
  have hmin : X ^ p - C c = minpoly F α := minpoly.eq_of_irreducible_of_monic hirr hroot hmon
  have hc0 : c ≠ 0 := by
    intro h0; apply hc 0; rw [h0, zero_pow hp.ne_zero]
  have hα0 : α ≠ 0 := by
    intro h0
    rw [h0, zero_pow hp.ne_zero] at hα
    exact hc0 ((_root_.map_eq_zero_iff _ (algebraMap F Ω).injective).mp hα.symm)
  have hr : 0 < ‖α‖ := norm_pos_iff.mpr hα0
  apply hasBoundedTraceFrame_adjoin_of_norm_aeval_derivative_minpoly hint hr
  · intro β hβ
    rw [← hmin, _root_.map_sub, _root_.map_pow, aeval_X, aeval_C, sub_eq_zero, ← hα] at hβ
    have := congrArg norm hβ
    rw [norm_pow, norm_pow] at this
    exact ((pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) hp.ne_zero).mp this).le
  · rw [← hmin, natDegree_X_pow_sub_C, derivative_sub, derivative_C, sub_zero, derivative_X_pow,
      _root_.map_mul, _root_.map_pow, aeval_X, aeval_C, _root_.map_natCast, norm_mul, norm_pow,
      hres p hp.ne_zero, one_mul]

theorem hasBoundedTraceFrame_adjoin_of_mem_range {F : Type*} [Field F] [Algebra F Ω] {α : Ω} (h : α ∈ Set.range (algebraMap F Ω)) :
    IsIntegral F α ∧ HasBoundedTraceFrame F F⟮α⟯ (algebraMap F⟮α⟯ Ω) := by
  obtain ⟨a, rfl⟩ := h
  refine ⟨isIntegral_algebraMap, hasBoundedTraceFrame_of_finrank_eq_one _ _ _ ?_⟩
  rw [IntermediateField.finrank_eq_one_iff, IntermediateField.adjoin_simple_eq_bot_iff]
  exact IntermediateField.algebraMap_mem _ a

def IsEtaleOrKummerStep (F : Type*) [Field F] [Algebra F Ω] (α : Ω) : Prop :=
  (∃ q : F[X], q.Monic ∧ (∀ i, ‖algebraMap F Ω (q.coeff i)‖ ≤ 1) ∧ aeval α q = 0 ∧
      ‖aeval α (derivative q)‖ = 1) ∨
    (∃ p : ℕ, p.Prime ∧ ∃ c : F, α ^ p = algebraMap F Ω c)

theorem hasBoundedTraceFrame_adjoin_of_isEtaleOrKummerStep {F : Type*} [Field F] [Algebra F Ω] [CharZero F]
    (hres : ∀ n : ℕ, n ≠ 0 → ‖(n : Ω)‖ = 1) {α : Ω} (h : IsEtaleOrKummerStep F α) :
    IsIntegral F α ∧ HasBoundedTraceFrame F F⟮α⟯ (algebraMap F⟮α⟯ Ω) := by
  rcases h with ⟨q, hq, hqc, hq0, hq1⟩ | ⟨p, hp, c, hα⟩
  · exact hasBoundedTraceFrame_adjoin_etale_root hq hqc hq0 hq1
  · by_cases hc : ∃ b : F, b ^ p = c
    · obtain ⟨b, rfl⟩ := hc
      by_cases hb : b = 0
      · subst hb
        rw [zero_pow hp.ne_zero, _root_.map_zero, pow_eq_zero_iff hp.ne_zero] at hα
        exact hasBoundedTraceFrame_adjoin_of_mem_range ⟨0, by rw [hα, _root_.map_zero]⟩
      · have hb' : algebraMap F Ω b ≠ 0 := (_root_.map_ne_zero_iff _ (algebraMap F Ω).injective).mpr hb
        set ζ := α / algebraMap F Ω b with hζ
        have hζp : ζ ^ p = 1 := by
          rw [hζ, div_pow, hα, _root_.map_pow, div_self (pow_ne_zero _ hb')]
        have hζn : ‖ζ‖ = 1 := by
          have := congrArg norm hζp
          rw [norm_pow, norm_one] at this
          exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hp.ne_zero).mp this
        have heq : F⟮α⟯ = F⟮ζ⟯ := by
          apply le_antisymm
          · rw [IntermediateField.adjoin_simple_le_iff]
            have : α = algebraMap F Ω b * ζ := by rw [hζ]; field_simp
            rw [this]
            exact MulMemClass.mul_mem (IntermediateField.algebraMap_mem _ b)
              (IntermediateField.mem_adjoin_simple_self F ζ)
          · rw [IntermediateField.adjoin_simple_le_iff, hζ]
            exact _root_.div_mem (IntermediateField.mem_adjoin_simple_self F α)
              (IntermediateField.algebraMap_mem _ b)
        have key : IsIntegral F ζ ∧ HasBoundedTraceFrame F F⟮ζ⟯ (algebraMap F⟮ζ⟯ Ω) := by
          refine hasBoundedTraceFrame_adjoin_etale_root (q := X ^ p - C 1) (monic_X_pow_sub_C 1 hp.ne_zero) ?_ ?_ ?_
          · intro i
            rw [coeff_sub, coeff_X_pow, coeff_C, _root_.map_sub]
            split_ifs <;> simp
          · rw [_root_.map_sub, _root_.map_pow (aeval ζ), aeval_X, aeval_C, _root_.map_one, hζp, sub_self]
          · rw [derivative_sub, derivative_C, sub_zero, derivative_X_pow, _root_.map_mul (aeval ζ),
              _root_.map_pow (aeval ζ), aeval_X, aeval_C, _root_.map_natCast, norm_mul, norm_pow, hζn, one_pow,
              mul_one, hres p hp.ne_zero]
        refine ⟨?_, heq ▸ key.2⟩
        have : α = algebraMap F Ω b * ζ := by rw [hζ]; field_simp
        rw [this]
        exact (isIntegral_algebraMap).mul key.1
    · push Not at hc
      exact hasBoundedTraceFrame_adjoin_prime_root hres hp hα hc

end Foliation.AllRanks.Local.LieAndTame
