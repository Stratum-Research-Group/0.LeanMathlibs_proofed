import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.UnitBallGaussNorm
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.IsometricAutomorphisms
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
universe u
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω]
  [Algebra k Ω]

section
variable {η : SeminormPoint vk K} {P : K →ₐ[k] Ω} {σ : Type}

theorem coeff_eval₂_eq_sum (τ' : K →+* MvPowerSeries σ K) (Q : MvPolynomial σ K) (m : σ →₀ ℕ) :
    coeff m (MvPolynomial.eval₂ τ' X Q) =
      ∑ d ∈ Q.support, if d ≤ m then coeff (m - d) (τ' (Q.coeff d)) else 0 := by
  classical
  rw [MvPolynomial.eval₂_eq, map_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  have hmon : (∏ i ∈ d.support, (X i : MvPowerSeries σ K) ^ d i) = monomial d 1 := by
    rw [MvPowerSeries.monomial_one_eq]; rfl
  rw [hmon, coeff_mul_monomial, mul_one]

variable (hP : IsIsometricEmbedding η P) (τ' : K →+* MvPowerSeries σ K) (hτ0 : ∀ f, constantCoeff (τ' f) = f)
  (hτb : ∀ f d, η.v (coeff d (τ' f)) ≤ η.v f)
include hP hτb

theorem toFun_coeff_eval₂_le_of_le (Q : MvPolynomial σ K) {m0 : ℝ} (hm0 : 0 ≤ m0) (h : ∀ d, η.v (Q.coeff d) ≤ m0) (x : σ →₀ ℕ) :
    η.v (coeff x (MvPolynomial.eval₂ τ' X Q)) ≤ m0 := by
  rw [coeff_eval₂_eq_sum, toFun_eq_norm_apply hP, map_sum]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hm0 fun d _ => ?_
  split_ifs
  · rw [← toFun_eq_norm_apply hP]; exact (hτb _ _).trans (h d)
  · rw [map_zero, norm_zero]; exact hm0

include hτ0 in
theorem exists_le_toFun_coeff_eval₂ (Q : MvPolynomial σ K) (d : σ →₀ ℕ) :
    ∃ x, η.v (Q.coeff d) ≤ η.v (coeff x (MvPolynomial.eval₂ τ' X Q)) := by
  classical
  by_cases hne : Q.support.Nonempty
  swap
  · refine ⟨0, ?_⟩
    rw [Finset.not_nonempty_iff_eq_empty] at hne
    have hz : Q.coeff d = 0 := by
      by_contra h
      have hm := MvPolynomial.mem_support_iff.2 h
      rw [hne] at hm
      simp at hm
    rw [hz, toFun_zero_of_isIsometricEmbedding hP]; exact η.nonneg _
  obtain ⟨d₁, hd₁, hmax⟩ := Q.support.exists_max_image (fun d => η.v (Q.coeff d)) hne
  set M := η.v (Q.coeff d₁)
  have hM : 0 < M := by
    rcases (η.nonneg (Q.coeff d₁)).lt_or_eq with h | h
    · exact h
    · exact absurd ((toFun_eq_zero_iff hP).1 h.symm) (MvPolynomial.mem_support_iff.1 hd₁)
  have hle : ∀ d, η.v (Q.coeff d) ≤ M := by
    intro d
    by_cases hd : d ∈ Q.support
    · exact hmax d hd
    · rw [MvPolynomial.notMem_support_iff.1 hd, toFun_zero_of_isIsometricEmbedding hP]; exact hM.le
  set S' := Q.support.filter (fun d => η.v (Q.coeff d) = M)
  obtain ⟨d₀, hmin⟩ := Finset.exists_minimal (s := S') ⟨d₁, Finset.mem_filter.2 ⟨hd₁, rfl⟩⟩
  have hd₀ := Finset.mem_filter.1 hmin.1
  refine ⟨d₀, (hle d).trans (le_of_eq ?_)⟩
  rw [coeff_eval₂_eq_sum, ← Finset.add_sum_erase _ _ hd₀.1, if_pos le_rfl, tsub_self,
    coeff_zero_eq_constantCoeff_apply, hτ0, toFun_eq_norm_apply hP, map_add]
  have hrest : ‖P (∑ x ∈ Q.support.erase d₀, if x ≤ d₀ then coeff (d₀ - x) (τ' (Q.coeff x)) else 0)‖ < M := by
    rw [map_sum]
    have hterm : ∀ x ∈ Q.support.erase d₀,
        ‖P (if x ≤ d₀ then coeff (d₀ - x) (τ' (Q.coeff x)) else 0)‖ < M := by
      intro x hx
      obtain ⟨hxd, hxs⟩ := Finset.mem_erase.1 hx
      split_ifs with hx'
      · rw [← toFun_eq_norm_apply hP]
        refine (hτb _ _).trans_lt (lt_of_le_of_ne (hle x) fun heq => hxd ?_)
        have hxS : x ∈ S' := Finset.mem_filter.2 ⟨hxs, heq⟩
        exact le_antisymm hx' (hmin.2 hxS hx')
      · rw [map_zero, norm_zero]; exact hM
    by_cases hn : (Q.support.erase d₀).Nonempty
    · obtain ⟨i, hi, hle'⟩ := IsUltrametricDist.exists_norm_finsetSum_le (Q.support.erase d₀)
        (fun x => P (if x ≤ d₀ then coeff (d₀ - x) (τ' (Q.coeff x)) else 0))
      exact hle'.trans_lt (hterm i (hi hn))
    · rw [Finset.not_nonempty_iff_eq_empty.1 hn, Finset.sum_empty, norm_zero]; exact hM
  have hx : ‖P (Q.coeff d₀)‖ = M := by rw [← toFun_eq_norm_apply hP, hd₀.2]
  rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [hx]; exact hrest.ne'), hx,
    max_eq_left hrest.le]
end

section
variable {η : SeminormPoint vk K} {P : K →ₐ[k] Ω} {N : ℕ} {a : Fin N → Ω}

theorem norm_eval₂_le_of_toFun_coeff_le (hP : IsIsometricEmbedding η P) (ha : ∀ i, ‖a i‖ ≤ 1) (Q : MvPolynomial (Fin N) K) {m0 : ℝ} (hm0 : 0 ≤ m0)
    (h : ∀ d, η.v (Q.coeff d) ≤ m0) : ‖MvPolynomial.eval₂ (P : K →+* Ω) a Q‖ ≤ m0 := by
  rw [MvPolynomial.eval₂_eq]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hm0 fun d _ => ?_
  rw [norm_mul, norm_prod]
  have h1 : ‖P (Q.coeff d)‖ ≤ m0 := by rw [← toFun_eq_norm_apply hP]; exact h d
  have h2 : ∏ i ∈ d.support, ‖a i ^ d i‖ ≤ 1 := Finset.prod_le_one₀ (fun _ _ => by positivity) fun i _ => by
    rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (ha i)
  calc _ ≤ m0 * 1 := mul_le_mul h1 h2 (by positivity) hm0
    _ = m0 := mul_one _

theorem toFun_coeff_le_norm_eval₂ (hP : IsIsometricEmbedding η P) {L : IntermediateField k Ω} (hL : IsImageField P L) (hg : IsGaussTuple (normValuation Ω) L.val a 1)
    (Q : MvPolynomial (Fin N) K) (d : Fin N →₀ ℕ) : η.v (Q.coeff d) ≤ ‖MvPolynomial.eval₂ (P : K →+* Ω) a Q‖ := by
  let PL : K →+* L := RingHom.codRestrict (P : K →+* Ω) L fun f => (hL (P f)).2 ⟨f, rfl⟩
  have key := hg.2 (MvPolynomial.map PL Q) d
  rw [MvPolynomial.eval₂_map, MvPolynomial.coeff_map] at key
  have e : (L.val : L →+* Ω).comp PL = (P : K →+* Ω) := RingHom.ext fun f => rfl
  rw [e] at key
  simp only [Pi.one_apply, one_pow, Finset.prod_const_one, mul_one, NormedField.valuation_apply] at key
  rw [toFun_eq_norm_apply hP]
  have h2 : ‖(L.val (PL (Q.coeff d)) : Ω)‖₊ ≤ ‖MvPolynomial.eval₂ (P : K →+* Ω) a Q‖₊ := by
    convert key using 3
  exact_mod_cast h2

theorem norm_eq_one_of_isGaussTuple {L : IntermediateField k Ω} (hg : IsGaussTuple (normValuation Ω) L.val a 1) (i : Fin N) : ‖a i‖ = 1 := by
  have h := hg.1 i
  simp only [NormedField.valuation_apply, Pi.one_apply] at h
  rw [← coe_nnnorm, h, NNReal.coe_one]
end

end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.IsometricAutomorphisms
