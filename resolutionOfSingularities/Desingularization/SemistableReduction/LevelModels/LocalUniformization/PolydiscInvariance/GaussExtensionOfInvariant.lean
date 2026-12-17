import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.MonicSupportedBelow
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.GaussExtensionProperties
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies Desingularization.SemistableReduction.TerminalPresentations.CubeTowers
universe u
variable {k K K' : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] [Field K'] [Algebra k K']

section
variable {ι : Type} [Fintype ι] [DecidableEq ι] {i : K →ₐ[k] K'} {v : ι → K'} {η : SeminormPoint vk K} {η' : SeminormPoint vk K'}

theorem apply_eval₂_eq_sum_onePlusXPow (τ' : PowerSeriesHom vk K' ι) (h1 : ∀ f, τ' (i f) = C (i f))
    (h2 : ∀ a, τ' (v a) = C (v a) * (1 + X a)) (P : MvPolynomial ι K) :
    τ' (MvPolynomial.eval₂ (i : K →+* K') v P) =
      ∑ d ∈ P.support, C ((i : K →+* K') (P.coeff d) * ∏ a ∈ d.support, v a ^ d a) * onePlusXPow K' d := by
  have h1' : ∀ f, τ' ((i : K →+* K') f) = C ((i : K →+* K') f) := h1
  rw [MvPolynomial.eval₂_eq, map_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [map_mul, map_prod, h1', map_mul, map_prod, onePlusXPow, mul_assoc, ← Finset.prod_mul_distrib]
  congr 1
  refine Finset.prod_congr rfl fun a _ => ?_
  rw [map_pow, h2, mul_pow, map_pow]

theorem isGaussExtension_of_isInvariantUnderUnitPolydisc (τ' : PowerSeriesHom vk K' ι) (S : Subalgebra vk.integer K) (hR : IsRestriction i η' η) (hS : IsLocalizationOf S η.R)
    (hS' : IsLocalizationOf (Algebra.adjoin vk.integer (i '' (S : Set K) ∪ Set.range v)) η'.R)
    (h1 : ∀ f, τ' (i f) = C (i f)) (h2 : ∀ a, τ' (v a) = C (v a) * (1 + X a)) (hF : IsInvariantUnderUnitPolydisc η' τ') :
    IsGaussExtension i v (fun a => η'.v (v a)) η η' := by
  have hva : ∀ a, v a ∈ η'.R := fun a => hS'.1 (Algebra.subset_adjoin (Or.inr ⟨a, rfl⟩))
  have hif : ∀ f ∈ η.R, (i : K →+* K') f ∈ η'.R := fun f hf => by rw [hR.1] at hf; exact hf
  have hle : Algebra.adjoin vk.integer (i '' (S : Set K) ∪ Set.range v) ≤
      Algebra.adjoin vk.integer (i '' (η.R : Set K) ∪ Set.range v) :=
    Algebra.adjoin_mono (Set.union_subset_union_left _ (Set.image_mono hS.1))
  have hA : Algebra.adjoin vk.integer (i '' (η.R : Set K) ∪ Set.range v) ≤ η'.R := by
    refine Algebra.adjoin_le ?_
    rintro _ (⟨f, hf, rfl⟩ | ⟨a, rfl⟩)
    · exact hif f hf
    · exact hva a
  refine ⟨hR, ⟨hA, fun x hx => ?_⟩, fun a => rfl, ?_⟩
  · obtain ⟨a, ha, b, hb, hu, rfl⟩ := hS'.2 x hx
    exact ⟨a, hle ha, b, hle hb, hu, rfl⟩
  intro P hP
  obtain ⟨T, hT⟩ : ∃ T : (ι →₀ ℕ) → K', ∀ d, T d = (i : K →+* K') (P.coeff d) * ∏ a ∈ d.support, v a ^ d a :=
    ⟨_, fun _ => rfl⟩
  have hTm : ∀ d, T d ∈ η'.R := fun d => by
    rw [hT]; exact η'.R.mul_mem (hif _ (hP d)) (Subalgebra.prod_mem _ fun a _ => η'.R.pow_mem (hva a) _)
  have hTv : ∀ d, η'.v (T d) = η.v (P.coeff d) * radiusPow (fun a => η'.v (v a)) d := by
    intro d
    have hpr := prod_mem_support_and_toFun_prod η' d.support (fun a => v a ^ d a) (fun a _ => η'.R.pow_mem (hva a) _)
    have hvi : η'.v ((i : K →+* K') (P.coeff d)) = η.v (P.coeff d) := (hR.2 _).symm
    rw [hT, η'.mul _ (hif _ (hP d)) _ hpr.1, hpr.2, hvi]
    congr 1; unfold radiusPow Finsupp.prod; refine Finset.prod_congr rfl fun a _ => ?_; rw [toFun_pow η' (hva a)]
  obtain ⟨x, hxd⟩ : ∃ x, x = MvPolynomial.eval₂ (i : K →+* K') v P := ⟨_, rfl⟩
  rw [← hxd]
  have hx : x ∈ η'.R := by rw [hxd]; exact hA (eval₂_mem_adjoin_of_coeffsIn i v hP)
  have hy : ∀ m, coeff m (τ' x) = ∑ d ∈ P.support, T d * coeff m (onePlusXPow K' d) := by
    intro m; rw [hxd, apply_eval₂_eq_sum_onePlusXPow τ' h1 h2 P, map_sum]
    refine Finset.sum_congr rfl fun d _ => ?_; rw [coeff_C_mul, hT]
  have hyb : ∀ m, coeff m (τ' x) ∈ η'.R ∧ η'.v (coeff m (τ' x)) ≤ η'.v x := by
    intro m; have := hF x hx; refine ⟨this.1 m, ?_⟩; have h := this.2 m; rwa [radiusPow_one, mul_one] at h
  have hV0 : 0 ≤ η'.v x := η'.nonneg x
  have step : ∀ m, (∀ d ∈ P.support, m ≤ d → m ≠ d → η'.v (T d) ≤ η'.v x) → η'.v (T m) ≤ η'.v x := by
    intro m ih
    by_cases hm : m ∈ P.support
    · have e := hy m
      rw [← Finset.add_sum_erase P.support (fun d => T d * coeff m (onePlusXPow K' d)) hm] at e
      rw [(isMonicSupportedBelow_onePlusXPow (vk := vk) m).2.1, mul_one] at e
      have hT' : T m = coeff m (τ' x) - ∑ d ∈ P.support.erase m, T d * coeff m (onePlusXPow K' d) := by
        rw [e]; ring
      have hs := sum_mem_support_and_toFun_sum_le η' (P.support.erase m) (fun d => T d * coeff m (onePlusXPow K' d)) hV0 (fun d hd => by
        have hb := mem_support_and_toFun_le_one_of_mem_bot η' ((isMonicSupportedBelow_onePlusXPow (vk := vk) d).2.2 m)
        refine ⟨η'.R.mul_mem (hTm d) hb.1, ?_⟩
        rw [η'.mul _ (hTm d) _ hb.1]
        by_cases hu : coeff m (onePlusXPow K' d) = 0
        · rw [hu, toFun_zero, mul_zero]; exact hV0
        · have hmd := (isMonicSupportedBelow_onePlusXPow (vk := vk) d).1 m hu
          have hd' := Finset.mem_erase.mp hd
          have := ih d hd'.2 hmd (Ne.symm hd'.1)
          calc η'.v (T d) * η'.v (coeff m (onePlusXPow K' d)) ≤ η'.v x * 1 :=
                mul_le_mul this hb.2 (η'.nonneg _) hV0
            _ = η'.v x := mul_one _)
      rw [hT']
      exact (toFun_sub_le_max η' (hyb m).1 hs.1).trans (max_le (hyb m).2 hs.2)
    · have : T m = 0 := by rw [hT, coeff_eq_zero_of_not_mem_support hm, map_zero, zero_mul]
      rw [this, toFun_zero]; exact hV0
  obtain ⟨deg, hdg⟩ : ∃ deg : (ι →₀ ℕ) → ℕ, ∀ m, deg m = ∑ a, m a := ⟨_, fun _ => rfl⟩
  have hdeg : ∀ m d, m ≤ d → m ≠ d → deg m < deg d := by
    intro m d hle hne
    rw [hdg, hdg]
    refine Finset.sum_lt_sum (fun a _ => hle a) ?_
    by_contra hc
    have hc' : ∀ a, d a ≤ m a := fun a => not_lt.mp (fun h => hc ⟨a, Finset.mem_univ a, h⟩)
    exact hne (Finsupp.ext fun a => le_antisymm (hle a) (hc' a))
  have main : ∀ n m, P.support.sup deg ≤ deg m + n → η'.v (T m) ≤ η'.v x := by
    intro n
    induction n with
    | zero =>
      intro m hm; refine step m fun d hd hle hne => absurd (Finset.le_sup (f := deg) hd) ?_
      have := hdeg m d hle hne; omega
    | succ n ih =>
      intro m hm; refine step m fun d hd hle hne => ih d ?_
      have := hdeg m d hle hne; omega
  intro d
  rw [← hTv d]
  exact main _ d (Nat.le_add_left _ _)

end
end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.GaussExtensionProperties
