import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.SumVariableEmbeddings
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.CommutesWithBall
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations

universe u
section
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {α σ σ' : Type}

lemma hasCoeffsIn_add {R : Subalgebra k K} {F G : MvPowerSeries α K} (hF : HasCoeffsIn (R : Set K) F) (hG : HasCoeffsIn (R : Set K) G) :
    HasCoeffsIn (R : Set K) (F + G) := fun d => by rw [map_add]; exact R.add_mem (hF d) (hG d)

lemma hasCoeffsIn_mul {R : Subalgebra k K} {F G : MvPowerSeries α K} (hF : HasCoeffsIn (R : Set K) F) (hG : HasCoeffsIn (R : Set K) G) :
    HasCoeffsIn (R : Set K) (F * G) := fun d => by
  classical
  rw [coeff_mul]; exact R.sum_mem fun p _ => R.mul_mem (hF _) (hG _)

lemma hasCoeffsIn_C {R : Subalgebra k K} {a : K} (ha : a ∈ R) : HasCoeffsIn (R : Set K) (C a : MvPowerSeries α K) := fun d => by
  classical
  rw [coeff_C]; split_ifs
  · exact ha
  · exact R.zero_mem

lemma hasCoeffsIn_X {R : Subalgebra k K} (j : α) : HasCoeffsIn (R : Set K) (X j : MvPowerSeries α K) := fun d => by
  classical
  rw [coeff_X]; split_ifs
  · exact R.one_mem
  · exact R.zero_mem

lemma hasCoeffsIn_rename_embInl {R : Subalgebra k K} {A : MvPowerSeries σ K} (hA : HasCoeffsIn (R : Set K) A) :
    HasCoeffsIn (R : Set K) (rename (embInl σ σ') A) := fun d => by
  classical
  rw [coeff_rename_embInl]; split_ifs
  · exact hA _
  · exact R.zero_mem

lemma hasCoeffsIn_mono {R₀ R : Subalgebra k K} (h : R₀ ≤ R) {A : MvPowerSeries α K} (hA : HasCoeffsIn (R₀ : Set K) A) :
    HasCoeffsIn (R : Set K) A := fun d => h (hA d)

lemma isUnitIn_one (R : Subalgebra k K) : IsUnitIn R (1 : K) := ⟨R.one_mem, one_ne_zero, by rw [inv_one]; exact R.one_mem⟩

lemma exists_coeffMapSumSwap_eq_rename_add_C_mul {R₀ R : Subalgebra k K} (q : K →+* MvPowerSeries σ' K) (hq0 : ∀ f, constantCoeff (q f) = f) (T : K)
    (hq : ∀ f ∈ R₀, ∀ d, d ≠ 0 → ∃ g ∈ R, coeff d (q f) = T * g) (A : MvPowerSeries σ K)
    (hA : HasCoeffsIn (R₀ : Set K) A) :
    ∃ H : MvPowerSeries (σ ⊕ σ') K, HasCoeffsIn (R : Set K) H ∧ killCompl (embInl σ σ') H = 0 ∧
      coeffMapSumSwap q A = rename (embInl σ σ') A + C T * H := by
  classical
  let H : MvPowerSeries (σ ⊕ σ') K := fun d =>
    if h : (splitMonomial d).2 = 0 then 0 else Classical.choose (hq _ (hA (splitMonomial d).1) _ h)
  have hH : ∀ d, coeff d H = if h : (splitMonomial d).2 = 0 then 0 else Classical.choose (hq _ (hA (splitMonomial d).1) _ h) :=
    fun d => rfl
  refine ⟨H, ?_, ?_, ?_⟩
  · intro d; rw [hH]; split_ifs with h
    · exact R.zero_mem
    · exact (Classical.choose_spec (hq _ (hA (splitMonomial d).1) _ h)).1
  · ext x; rw [coeff_killCompl, hH, map_zero]; simp
  · ext d; rw [coeff_qq, map_add, coeff_rename_embInl, coeff_C_mul, hH]
    split_ifs with h
    · rw [h, coeff_zero_eq_constantCoeff_apply, hq0]; simp
    · rw [zero_add]; exact (Classical.choose_spec (hq _ (hA (splitMonomial d).1) _ h)).2

lemma eq_of_C_mul_eq_C_mul {T : K} (hT : T ≠ 0) {F G : MvPowerSeries α K} (h : C T * F = C T * G) : F = G := by
  have h1 : C T⁻¹ * C T = (1 : MvPowerSeries α K) := by rw [← map_mul, inv_mul_cancel₀ hT, map_one]
  calc F = C T⁻¹ * (C T * F) := by rw [← mul_assoc, h1, one_mul]
    _ = G := by rw [h, ← mul_assoc, h1, one_mul]

lemma killCompl_embInr_eq_one_of_rename_mul_eq_one {U : MvPowerSeries σ K} {Ui' : MvPowerSeries (σ ⊕ σ') K} (hU1 : constantCoeff U = 1)
    (h : rename (embInl σ σ') U * Ui' = 1) : killCompl (embInr σ σ') Ui' = (1 : MvPowerSeries σ' K) := by
  have := congrArg (killCompl (embInr σ σ')) h
  rwa [map_mul, map_one, killCompl_eR_rename_eL, hU1, map_one, one_mul] at this

lemma constantCoeff_subst_of_constantCoeff_eq_zero {β : Type} (c : α → MvPowerSeries β K) (hc : HasSubst c) (hc0 : ∀ s, constantCoeff (c s) = 0)
    (W : MvPowerSeries α K) : constantCoeff (subst c W) = constantCoeff W := by
  have h := constantCoeff_subst_eq_zero hc hc0 (f := W - C (constantCoeff W)) (by simp)
  rw [subst_sub hc, map_sub, sub_eq_zero, subst_C, constantCoeff_C] at h
  exact h

lemma coeffMapSumSwap_eq_rename_of_hasCoeffsIn_bot (q : K →+* MvPowerSeries σ' K) (hqk : ∀ c : Desingularization.LogResolution.primeSubfield k, q (algebraMap _ K c) = C (algebraMap _ K c))
    {w : MvPowerSeries σ K} (hw : HasCoeffsIn ((⊥ : Subalgebra (Desingularization.LogResolution.primeSubfield k) K) : Set K) w) : coeffMapSumSwap q w = rename (embInl σ σ') w := by
  classical
  ext d
  rw [coeff_qq, coeff_rename_embInl]
  obtain ⟨c, hc⟩ := Algebra.mem_bot.1 (hw (splitMonomial d).1)
  rw [← hc, hqk, coeff_C]

lemma splitMonomial_equivMapDomain_sumComm (d : (σ ⊕ σ') →₀ ℕ) :
    splitMonomial (Finsupp.equivMapDomain (Equiv.sumComm σ σ') d) = ((splitMonomial d).2, (splitMonomial d).1) := by
  refine Prod.ext ?_ ?_ <;> ext y <;> rfl

end
end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.CommutesWithBall
